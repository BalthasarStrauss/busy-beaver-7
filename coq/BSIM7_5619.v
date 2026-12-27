(* BSIM7_5619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50923344053636 ops=31935923 p=8 *)
Lemma bsim_5619_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE---_1LF0LF_1LG0LC_0LB0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31935939). vm_cast_no_check (eq_refl (Some true)). Qed.
