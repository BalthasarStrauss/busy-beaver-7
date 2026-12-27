(* BSIM7_11460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62833160701702 ops=47442836 p=8 *)
Lemma bsim_11460_00 : halts (TM_from_str "1RB1LG_1LC0LF_1LD0RC_0LE0LG_1LF---_0LG1RA_1RA1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47442852). vm_cast_no_check (eq_refl (Some true)). Qed.
