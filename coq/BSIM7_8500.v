(* BSIM7_8500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128966372006894 ops=40170553 p=12 *)
Lemma bsim_8500_00 : halts (TM_from_str "1RB0LA_1RC0RG_1LD0RF_1LA0RE_0RB1LD_---1RG_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40170569). vm_cast_no_check (eq_refl (Some true)). Qed.
