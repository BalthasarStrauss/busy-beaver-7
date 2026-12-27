(* BSIM7_8830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69643988135679 ops=40708060 p=12 *)
Lemma bsim_8830_00 : halts (TM_from_str "1RB---_1RC0LD_0LD0RE_0LG1LE_1RB0RF_1RE1RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40708076). vm_cast_no_check (eq_refl (Some true)). Qed.
