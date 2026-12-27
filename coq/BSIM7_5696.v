(* BSIM7_5696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1677355759609 ops=36140192 p=12 *)
Lemma bsim_5696_00 : halts (TM_from_str "1RB0RD_1RC0LC_1LD0RC_1RA1LE_0LF0LB_1LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36140208). vm_cast_no_check (eq_refl (Some true)). Qed.
