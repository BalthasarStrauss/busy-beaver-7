(* BSIM7_4922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72085813263208 ops=26987862 p=12 *)
Lemma bsim_4922_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LB1LF_1RB0RG_0RA---_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26987878). vm_cast_no_check (eq_refl (Some true)). Qed.
