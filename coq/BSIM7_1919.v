(* BSIM7_1919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57753604720 ops=27744580 p=12 *)
Lemma bsim_1919_00 : halts (TM_from_str "1RB0RE_1LC0LF_1RD0LB_0RE0RC_1RA0RG_1LB1LB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27744596). vm_cast_no_check (eq_refl (Some true)). Qed.
