(* BSIM7_12615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106408708051 ops=41384118 p=8 *)
Lemma bsim_12615_00 : halts (TM_from_str "1RB1RA_1RC0RF_0LD0RD_1LE1LC_1RA0RG_1LD1RE_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384134). vm_cast_no_check (eq_refl (Some true)). Qed.
