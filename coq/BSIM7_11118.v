(* BSIM7_11118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166800013541311 ops=36039552 p=12 *)
Lemma bsim_11118_00 : halts (TM_from_str "1RB0LG_1RC0RB_0RD1RB_0LE0RE_1LF1RE_0LA0LE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36039568). vm_cast_no_check (eq_refl (Some true)). Qed.
