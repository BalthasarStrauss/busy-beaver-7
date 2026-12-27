(* BSIM7_5797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57508869497088 ops=29606937 p=8 *)
Lemma bsim_5797_00 : halts (TM_from_str "1RB1LC_1RC1RF_1LD0LE_0RB1LE_1LF1LA_0LG0LE_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29606953). vm_cast_no_check (eq_refl (Some true)). Qed.
