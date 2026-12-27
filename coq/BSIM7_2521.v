(* BSIM7_2521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6664074879322 ops=20207211 p=12 *)
Lemma bsim_2521_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_0RE0LB_0RF---_1LF1LB_0LG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20207227). vm_cast_no_check (eq_refl (Some true)). Qed.
