(* BSIM7_18072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25975819291630 ops=20421813 p=12 *)
Lemma bsim_18072_00 : halts (TM_from_str "1RB---_0RC1RB_1LD1RE_1LE1LD_0RG0RF_0RE0LC_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20421829). vm_cast_no_check (eq_refl (Some true)). Qed.
