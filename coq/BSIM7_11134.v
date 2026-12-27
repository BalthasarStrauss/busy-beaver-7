(* BSIM7_11134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105089376579 ops=38910156 p=12 *)
Lemma bsim_11134_00 : halts (TM_from_str "1RB1RE_1LC0RD_0RB1LC_---1RA_0RF0LF_0LA1LG_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38910172). vm_cast_no_check (eq_refl (Some true)). Qed.
