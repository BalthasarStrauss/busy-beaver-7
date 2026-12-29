(* BSIM7_4812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4987756937008 ops=23422135 p=8 *)
Lemma bsim_4812_00 : halts (TM_from_str "1RB0LD_1LC1LB_1LE0RA_0RE---_1RC1LF_0LG1LC_0LB1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23422151). vm_cast_no_check (eq_refl (Some true)). Qed.
