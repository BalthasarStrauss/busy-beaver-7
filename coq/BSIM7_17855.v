(* BSIM7_17855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538153316785 ops=24956489 p=12 *)
Lemma bsim_17855_00 : halts (TM_from_str "1RB1LE_1LC1RE_---0RD_1LA0RD_1RF0LE_1RG0RA_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24956505). vm_cast_no_check (eq_refl (Some true)). Qed.
