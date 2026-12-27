(* BSIM7_10434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34940964562 ops=44518586 p=8 *)
Lemma bsim_10434_00 : halts (TM_from_str "1RB0LC_0RC1RG_0LD0RF_1LE---_1LA0RC_1RE1RF_1LB1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44518602). vm_cast_no_check (eq_refl (Some true)). Qed.
