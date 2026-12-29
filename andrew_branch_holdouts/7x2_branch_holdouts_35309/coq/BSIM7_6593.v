(* BSIM7_6593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=888874029417002 ops=129828627 p=12 *)
Lemma bsim_6593_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE0LG_1RF1LE_1LE0LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 129828643). vm_cast_no_check (eq_refl (Some true)). Qed.
