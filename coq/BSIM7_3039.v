(* BSIM7_3039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166018084078680 ops=34643238 p=12 *)
Lemma bsim_3039_00 : halts (TM_from_str "1RB1LE_0LC1RG_0RE1LD_0LB0LA_1RF---_1RG0RF_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34643254). vm_cast_no_check (eq_refl (Some true)). Qed.
