(* BSIM7_7047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96027574242386 ops=34784764 p=12 *)
Lemma bsim_7047_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE1LG_1LA0LD_0LB1RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34784780). vm_cast_no_check (eq_refl (Some true)). Qed.
