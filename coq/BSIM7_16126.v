(* BSIM7_16126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368781929319 ops=20322167 p=10 *)
Lemma bsim_16126_00 : halts (TM_from_str "1RB0RB_1LC1RG_1LD0LB_1RE1RC_1RF0RF_0RA0RE_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
