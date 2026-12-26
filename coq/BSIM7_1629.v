(* BSIM7_1629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28625128847749 ops=20838232 p=12 *)
Lemma bsim_1629_00 : halts (TM_from_str "1RB0LF_1LC0RB_1LE1LD_1LB0LG_1RF1RA_---1RB_0LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20838248). vm_cast_no_check (eq_refl (Some true)). Qed.
