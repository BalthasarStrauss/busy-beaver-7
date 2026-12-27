(* BSIM7_10330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47889613064301 ops=44039944 p=3 *)
Lemma bsim_10330_00 : halts (TM_from_str "1RB0RD_0RC1RF_1LD0RA_0LE1RE_1LF0LC_1RB1RG_---0LE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 44039960). vm_cast_no_check (eq_refl (Some true)). Qed.
