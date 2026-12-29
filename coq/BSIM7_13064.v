(* BSIM7_13064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262402918250 ops=33328632 p=12 *)
Lemma bsim_13064_00 : halts (TM_from_str "1RB1LA_1RC1RE_0LD---_0RE0LD_1RF0RG_1LD1LA_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328648). vm_cast_no_check (eq_refl (Some true)). Qed.
