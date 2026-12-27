(* BSIM7_7748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41961891055 ops=29577182 p=8 *)
Lemma bsim_7748_00 : halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_1LF1LB_1RF0RE_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29577198). vm_cast_no_check (eq_refl (Some true)). Qed.
