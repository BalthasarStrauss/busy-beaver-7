(* BSIM7_3322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52565666953050 ops=36619034 p=12 *)
Lemma bsim_3322_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD0RG_1LE1LD_1RF0LD_0LF1RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36619050). vm_cast_no_check (eq_refl (Some true)). Qed.
