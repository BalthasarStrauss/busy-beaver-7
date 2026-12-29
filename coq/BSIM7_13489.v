(* BSIM7_13489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26371225702440 ops=21837487 p=12 *)
Lemma bsim_13489_00 : halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0RA1RF_0LD---_0RG0LC_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21837503). vm_cast_no_check (eq_refl (Some true)). Qed.
