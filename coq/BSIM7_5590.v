(* BSIM7_5590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199237550263467 ops=27564494 p=12 *)
Lemma bsim_5590_00 : halts (TM_from_str "1RB1LD_1RC0RD_1LA1RF_1LG1RE_1RD0LC_0LE---_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27564510). vm_cast_no_check (eq_refl (Some true)). Qed.
