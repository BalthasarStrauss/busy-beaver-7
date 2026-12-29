(* BSIM7_13642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553183377734 ops=20567423 p=12 *)
Lemma bsim_13642_00 : halts (TM_from_str "1RB1RE_0RC0LE_1LD0LD_1RA1LG_0RF1RE_1LC0RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20567439). vm_cast_no_check (eq_refl (Some true)). Qed.
