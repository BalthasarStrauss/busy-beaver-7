(* BSIM7_13071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37229182505795 ops=34408351 p=12 *)
Lemma bsim_13071_00 : halts (TM_from_str "1RB0LB_0LC0RC_1RE1LD_1LB1LG_0RF0RE_0LA1RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34408367). vm_cast_no_check (eq_refl (Some true)). Qed.
