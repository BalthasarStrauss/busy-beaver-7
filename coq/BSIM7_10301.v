(* BSIM7_10301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124678109236958 ops=43965587 p=12 *)
Lemma bsim_10301_00 : halts (TM_from_str "1RB0RG_0LC0LB_1LD1RD_1RE1LB_1LD1RF_0RA0RE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43965603). vm_cast_no_check (eq_refl (Some true)). Qed.
