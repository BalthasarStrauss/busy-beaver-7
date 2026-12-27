(* BSIM7_9589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71513744684872 ops=22510309 p=10 *)
Lemma bsim_9589_00 : halts (TM_from_str "1RB1RD_0LC0RB_0RA1LD_1LC0LE_0LG0LF_1RC---_0LB1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22510325). vm_cast_no_check (eq_refl (Some true)). Qed.
