(* BSIM7_6181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37267164902 ops=95588587 p=4 *)
Lemma bsim_6181_00 : halts (TM_from_str "1RB1RE_0RC---_1RD0LA_0RE0RA_1LF1RD_0LG0LF_1LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 95588603). vm_cast_no_check (eq_refl (Some true)). Qed.
