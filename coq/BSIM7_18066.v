(* BSIM7_18066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42660201817 ops=21807435 p=12 *)
Lemma bsim_18066_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0LA_1RD1LC_1RB0RF_1RG0RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21807451). vm_cast_no_check (eq_refl (Some true)). Qed.
