(* BSIM7_15426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70121310866 ops=25633862 p=12 *)
Lemma bsim_15426_00 : halts (TM_from_str "1RB0LB_1RC1RF_0LD0LA_0RE1LD_---0LF_1RG1LE_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
