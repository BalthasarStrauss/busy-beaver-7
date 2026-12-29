(* BSIM7_4262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724205533 ops=48019554 p=12 *)
Lemma bsim_4262_00 : halts (TM_from_str "1RB1RE_1LC1RF_0RD1LC_---1LE_1RA1LF_0RG0LE_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
