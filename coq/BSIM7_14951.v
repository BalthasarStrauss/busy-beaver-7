(* BSIM7_14951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20405234369273 ops=22396330 p=12 *)
Lemma bsim_14951_00 : halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0LC_1RF0RF_0RG0LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22396346). vm_cast_no_check (eq_refl (Some true)). Qed.
