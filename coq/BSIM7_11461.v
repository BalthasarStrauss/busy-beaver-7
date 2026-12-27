(* BSIM7_11461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74257338359564 ops=47442836 p=8 *)
Lemma bsim_11461_00 : halts (TM_from_str "1RB1RD_1LC0LG_1LD0RC_0LE0LF_1LF---_1LA1LB_1LA1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47442852). vm_cast_no_check (eq_refl (Some true)). Qed.
