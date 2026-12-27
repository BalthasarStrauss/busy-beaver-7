(* BSIM7_10650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49638849979355 ops=34408351 p=12 *)
Lemma bsim_10650_00 : halts (TM_from_str "1RB0LB_0LC0RC_1RE1LD_1LB1LG_1RF0RE_0LC0LB_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34408367). vm_cast_no_check (eq_refl (Some true)). Qed.
