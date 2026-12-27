(* BSIM7_2954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25137715315656 ops=24038735 p=12 *)
Lemma bsim_2954_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LE1RB_1RA0LC_0RD1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24038751). vm_cast_no_check (eq_refl (Some true)). Qed.
