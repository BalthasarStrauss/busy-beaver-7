(* BSIM7_7118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61120896912867 ops=24122126 p=12 *)
Lemma bsim_7118_00 : halts (TM_from_str "1RB0LE_1RC0RE_0RD0LC_1LE1RD_1LC1RF_---0RG_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24122142). vm_cast_no_check (eq_refl (Some true)). Qed.
