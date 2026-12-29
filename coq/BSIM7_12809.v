(* BSIM7_12809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546966590740 ops=24932067 p=12 *)
Lemma bsim_12809_00 : halts (TM_from_str "1RB1LB_0LC1LD_1LA1RC_0LG1RE_1RF0RE_0LA0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24932083). vm_cast_no_check (eq_refl (Some true)). Qed.
