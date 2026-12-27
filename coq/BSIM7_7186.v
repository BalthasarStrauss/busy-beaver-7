(* BSIM7_7186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61204595861183 ops=33191586 p=12 *)
Lemma bsim_7186_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1RE1LC_1RF0RF_0RA1RE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33191602). vm_cast_no_check (eq_refl (Some true)). Qed.
