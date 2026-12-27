(* BSIM7_6261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225911369852 ops=20765783 p=7 *)
Lemma bsim_6261_00 : halts (TM_from_str "1RB1LG_0LC0RF_1LD1LB_1LE1LC_0LF1LE_1LA1RC_---0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20765799). vm_cast_no_check (eq_refl (Some true)). Qed.
