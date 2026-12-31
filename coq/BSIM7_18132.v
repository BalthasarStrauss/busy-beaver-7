(* BSIM7_18132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25854599061712 ops=20430486 p=12 *)
Lemma bsim_18132_00 : halts (TM_from_str "1RB0RD_1LC0RA_1LE1LA_1RA0LB_0LF1LD_0RG1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20430502). vm_cast_no_check (eq_refl (Some true)). Qed.
