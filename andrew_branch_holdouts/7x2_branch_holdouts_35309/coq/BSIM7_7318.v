(* BSIM7_7318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7105081382141702 ops=277260745 p=12 *)
Lemma bsim_7318_00 : halts (TM_from_str "1RB0LA_1RC1RE_0LD0LF_1RF0LE_---0RC_1LA0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 277260761). vm_cast_no_check (eq_refl (Some true)). Qed.
