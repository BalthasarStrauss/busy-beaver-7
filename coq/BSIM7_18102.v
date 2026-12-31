(* BSIM7_18102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37008034700 ops=20070543 p=12 *)
Lemma bsim_18102_00 : halts (TM_from_str "1RB0RC_0RC1RE_1RD1LG_1LE1LG_0RF1LD_---1RA_0LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20070559). vm_cast_no_check (eq_refl (Some true)). Qed.
