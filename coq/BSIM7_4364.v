(* BSIM7_4364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119155141510878 ops=34414389 p=12 *)
Lemma bsim_4364_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0RF_1LF1LE_1RF0LC_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34414405). vm_cast_no_check (eq_refl (Some true)). Qed.
