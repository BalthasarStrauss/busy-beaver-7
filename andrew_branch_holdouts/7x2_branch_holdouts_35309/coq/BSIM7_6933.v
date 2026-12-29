(* BSIM7_6933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120395085051 ops=230369892 p=4 *)
Lemma bsim_6933_00 : halts (TM_from_str "1RB0RG_0RC---_1RD0LA_0RE0RA_1LF1RD_0LG0LF_1LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 230369908). vm_cast_no_check (eq_refl (Some true)). Qed.
