(* BSIM7_10637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74414093602 ops=32307387 p=12 *)
Lemma bsim_10637_00 : halts (TM_from_str "1RB1LA_0RC1RF_0LD0LA_1RE0RC_1LC1LE_1RG0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32307403). vm_cast_no_check (eq_refl (Some true)). Qed.
