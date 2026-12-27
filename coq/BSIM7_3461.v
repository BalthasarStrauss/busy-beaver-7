(* BSIM7_3461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132979281993 ops=39491412 p=8 *)
Lemma bsim_3461_00 : halts (TM_from_str "1RB1RF_1LC0LG_1RD0LB_1RA0RE_0LC---_1RD0RA_1LC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39491428). vm_cast_no_check (eq_refl (Some true)). Qed.
