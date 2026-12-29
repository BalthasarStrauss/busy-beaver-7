(* BSIM7_6071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33983471524 ops=89198903 p=4 *)
Lemma bsim_6071_00 : halts (TM_from_str "1RB0LA_0RC---_1RD0LA_0RE0RA_1LF1RD_0LG0LF_1LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 89198919). vm_cast_no_check (eq_refl (Some true)). Qed.
