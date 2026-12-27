(* BSIM7_8418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61212540257188 ops=39670212 p=12 *)
Lemma bsim_8418_00 : halts (TM_from_str "1RB1RB_0LC1RE_0LD1LC_0RE0LC_1LF1RG_1LA---_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39670228). vm_cast_no_check (eq_refl (Some true)). Qed.
