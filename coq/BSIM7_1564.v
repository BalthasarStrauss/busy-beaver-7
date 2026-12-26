(* BSIM7_1564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39423080179 ops=23996373 p=12 *)
Lemma bsim_1564_00 : halts (TM_from_str "1RB0RG_1LC1LA_---0RD_0LG1RE_1LF1RB_1RC1LE_1RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996389). vm_cast_no_check (eq_refl (Some true)). Qed.
