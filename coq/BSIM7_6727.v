(* BSIM7_6727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52089740950550 ops=29113981 p=7 *)
Lemma bsim_6727_00 : halts (TM_from_str "1RB1RE_0LC0RA_0LG1LD_1LA0LF_1RB1LB_1LC---_0LE1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29113997). vm_cast_no_check (eq_refl (Some true)). Qed.
