(* BSIM7_16146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25250326550293 ops=20443854 p=12 *)
Lemma bsim_16146_00 : halts (TM_from_str "1RB1RF_1LC0LB_1RD1LB_1RE1RC_0RA0LF_---0RG_0LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20443870). vm_cast_no_check (eq_refl (Some true)). Qed.
