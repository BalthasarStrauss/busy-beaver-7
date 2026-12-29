(* BSIM7_12540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33025271076704 ops=34502590 p=6 *)
Lemma bsim_12540_00 : halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_0RE0LA_1RF---_1LC1LF_1RA1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34502606). vm_cast_no_check (eq_refl (Some true)). Qed.
