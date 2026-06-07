declare const ByteBrand: unique symbol;
declare const PtrBrand: unique symbol;
declare const NatBrand: unique symbol;

export type Fin256 = {
    readonly value: number,
    readonly [ByteBrand]: void
}
export type Fin30000 = {
    readonly value: number,
    readonly [PtrBrand]: void
}
export type Nat = {
    readonly value: number,
    readonly [NatBrand]: void
}

function unsafeFin256(v: number): Fin256 {
    return {
        value: v
    } as Fin256
}
function unsafeFin30000(v: number): Fin30000 {
    return {
        value: v
    } as Fin30000
}
function unsafeNat(v: number): Nat {
    return {
        value: v
    } as Nat;
}

function mod256(v: number): number {
    return (v % 256 + 256) % 256
}
function mod30000(v: number): number {
    return (v % 30000 + 30000) % 30000
}
function toInt(v: number): number {
    return Math.floor(v);
}
function toNat(v: number): number {
    return v < 0 ? 0 : v;
}

export const fin256 = {
    create(v: number): Fin256 {
        return unsafeFin256(mod256(toInt(v)))
    },
    zero(): Fin256 {
        return unsafeFin256(0);
    },
    inc(v: Fin256): Fin256 {
        return unsafeFin256(mod256(v.value + 1))
    },
    dec(v: Fin256): Fin256 {
        return unsafeFin256(mod256(v.value - 1))
    },
    eq(v1: Fin256, v2: Fin256) {
        return v1.value === v2.value
    },
}

export const fin30000 = {
    zero(): Fin30000 {
        return unsafeFin30000(0);
    },
    inc(v: Fin30000): Fin30000 {
        return unsafeFin30000(mod30000(v.value + 1));
    },
    dec(v: Fin30000): Fin30000 {
        return unsafeFin30000(mod30000(v.value - 1));
    }
}

export const nat = {
    create(n: number): Nat {
        return unsafeNat(toNat(toInt(n)));
    },
    zero(): Nat {
        return unsafeNat(0);
    },
    inc(v: Nat): Nat {
        return unsafeNat(toNat(v.value + 1));
    },
    dec(v: Nat): Nat {
        return unsafeNat(toNat(v.value - 1));
    }
}
