(* BSIM7_15186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107042243191281 ops=26262936 p=10 *)
Lemma bsim_15186_00 : halts (TM_from_str "1RB1LF_1RC0RG_1RD0LC_1LE0RE_0RA1RA_0LB1LC_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26262952). vm_cast_no_check (eq_refl (Some true)). Qed.
