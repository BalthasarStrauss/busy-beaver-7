(* BSIM7_11778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512602644 ops=22479256 p=12 *)
Lemma bsim_11778_00 : halts (TM_from_str "1RB0RG_1LC1RF_---1LD_1RE1LF_0RA1RB_0LD1LG_1RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22479272). vm_cast_no_check (eq_refl (Some true)). Qed.
