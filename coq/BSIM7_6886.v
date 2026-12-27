(* BSIM7_6886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42175926409824 ops=32017213 p=12 *)
Lemma bsim_6886_00 : halts (TM_from_str "1RB1LG_0RC---_1RD0LG_1RE0LE_1LF0RC_0LF0LA_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32017229). vm_cast_no_check (eq_refl (Some true)). Qed.
