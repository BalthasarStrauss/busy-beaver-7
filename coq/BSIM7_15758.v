(* BSIM7_15758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26099706307608 ops=20251366 p=12 *)
Lemma bsim_15758_00 : halts (TM_from_str "1RB---_0RC1RA_0RD0RF_1LE0LD_1RF0LD_1RG0RE_1LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20251382). vm_cast_no_check (eq_refl (Some true)). Qed.
