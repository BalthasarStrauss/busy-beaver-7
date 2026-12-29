(* BSIM7_11651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3753499060241 ops=46529910 p=12 *)
Lemma bsim_11651_00 : halts (TM_from_str "1RB1RC_0RC0RE_1LD1RA_1LE1LG_1RF0LD_---0RA_1LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46529926). vm_cast_no_check (eq_refl (Some true)). Qed.
