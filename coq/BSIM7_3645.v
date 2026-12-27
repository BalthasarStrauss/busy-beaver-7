(* BSIM7_3645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50119823366 ops=40036420 p=12 *)
Lemma bsim_3645_00 : halts (TM_from_str "1RB0RB_1LA0RC_0LD0RG_1LE---_0LB1LF_1RG1LC_1RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40036436). vm_cast_no_check (eq_refl (Some true)). Qed.
