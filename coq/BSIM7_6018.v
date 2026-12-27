(* BSIM7_6018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96756947863 ops=35615204 p=8 *)
Lemma bsim_6018_00 : halts (TM_from_str "1RB0RE_1RC1LB_0RD1LA_0LE---_1LF0LC_1RG1LB_1RA0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35615220). vm_cast_no_check (eq_refl (Some true)). Qed.
