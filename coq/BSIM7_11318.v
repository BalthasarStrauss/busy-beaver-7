(* BSIM7_11318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138557258251213 ops=46823271 p=9 *)
Lemma bsim_11318_00 : halts (TM_from_str "1RB0RC_1LC1RF_1RE0RD_0RB1RD_---1LF_1RG1LF_1RA0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46823287). vm_cast_no_check (eq_refl (Some true)). Qed.
