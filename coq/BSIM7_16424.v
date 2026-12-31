(* BSIM7_16424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120008773514856 ops=21804954 p=12 *)
Lemma bsim_16424_00 : halts (TM_from_str "1RB0RF_1LC1RF_0LD0LB_1RE0RG_0RA---_0RC0RG_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21804970). vm_cast_no_check (eq_refl (Some true)). Qed.
