(* BSIM7_5069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25021169079166 ops=20066198 p=10 *)
Lemma bsim_5069_00 : halts (TM_from_str "1RB---_0RC0RG_1RD1LA_1RE0RE_1LF1RA_1LB0LF_0LA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20066214). vm_cast_no_check (eq_refl (Some true)). Qed.
