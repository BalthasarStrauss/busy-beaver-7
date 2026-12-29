(* BSIM7_5745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824193 ops=88783930 p=9 *)
Lemma bsim_5745_00 : halts (TM_from_str "1RB0LG_1RC0RE_0LD---_1LA1LD_1LB0RF_1LA1RF_1RG1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
