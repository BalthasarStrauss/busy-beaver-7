(* BSIM7_9714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32948278058 ops=39913622 p=12 *)
Lemma bsim_9714_00 : halts (TM_from_str "1RB0LD_1LC0RF_1LF1RD_1RF0RE_0LC1RG_0RA0LB_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39913638). vm_cast_no_check (eq_refl (Some true)). Qed.
