(* BSIM7_7080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5331474875650 ops=20207211 p=12 *)
Lemma bsim_7080_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1RE0LB_0LA---_0RG1RD_1LG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20207227). vm_cast_no_check (eq_refl (Some true)). Qed.
