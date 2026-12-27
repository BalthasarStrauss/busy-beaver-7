(* BSIM7_8491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475345811867 ops=40124480 p=12 *)
Lemma bsim_8491_00 : halts (TM_from_str "1RB0RG_1LC0LA_1LD0LB_1RE0RC_---1RF_0RG1RD_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40124496). vm_cast_no_check (eq_refl (Some true)). Qed.
