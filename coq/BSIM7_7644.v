(* BSIM7_7644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115628326460644 ops=26746485 p=12 *)
Lemma bsim_7644_00 : halts (TM_from_str "1RB1LC_0LA1LE_1LD0LB_1RE0LF_1LG0RF_1RE1LD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26746501). vm_cast_no_check (eq_refl (Some true)). Qed.
