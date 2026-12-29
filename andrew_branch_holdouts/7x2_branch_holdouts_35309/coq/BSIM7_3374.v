(* BSIM7_3374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15007166051637 ops=30199344 p=12 *)
Lemma bsim_3374_00 : halts (TM_from_str "1RB0LF_1RC0RC_1LB1RD_0RE0RB_1LF0LG_1LA1LF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30199360). vm_cast_no_check (eq_refl (Some true)). Qed.
