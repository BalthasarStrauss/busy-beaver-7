(* BSIM7_7270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36217424372 ops=26949135 p=12 *)
Lemma bsim_7270_00 : halts (TM_from_str "1RB1LF_1LC1LE_1LD0LB_1LA1RD_---1RD_1LA0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26949151). vm_cast_no_check (eq_refl (Some true)). Qed.
