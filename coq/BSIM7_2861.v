(* BSIM7_2861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89991269280 ops=35888446 p=12 *)
Lemma bsim_2861_00 : halts (TM_from_str "1RB1RE_0LC0RE_1LE0LD_1LE1LD_1RA1LF_0RG0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888462). vm_cast_no_check (eq_refl (Some true)). Qed.
