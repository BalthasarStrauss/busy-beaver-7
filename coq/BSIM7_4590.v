(* BSIM7_4590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79138446208140 ops=29955964 p=12 *)
Lemma bsim_4590_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE1LA_0RB0RF_1LF0RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29955980). vm_cast_no_check (eq_refl (Some true)). Qed.
