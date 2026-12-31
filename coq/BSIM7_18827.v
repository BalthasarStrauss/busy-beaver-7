(* BSIM7_18827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48884108473 ops=25112465 p=12 *)
Lemma bsim_18827_00 : halts (TM_from_str "1RB1LB_0RC0RD_1LA---_1LE1LA_1LF0LD_0LB0RG_1LD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112481). vm_cast_no_check (eq_refl (Some true)). Qed.
