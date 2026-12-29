(* BSIM7_12427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36949734755209 ops=20891050 p=12 *)
Lemma bsim_12427_00 : halts (TM_from_str "1RB0LA_0RC1RG_1RD1LA_0LD0RE_1LE1RF_1RA1RC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20891066). vm_cast_no_check (eq_refl (Some true)). Qed.
