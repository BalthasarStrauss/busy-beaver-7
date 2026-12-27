(* BSIM7_6622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70477397970693 ops=36363801 p=12 *)
Lemma bsim_6622_00 : halts (TM_from_str "1RB0RB_1RC1RA_1LD0LB_0LG1LE_1LA1RF_0LD1LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36363817). vm_cast_no_check (eq_refl (Some true)). Qed.
