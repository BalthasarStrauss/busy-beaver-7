(* BSIM7_1804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74873022408160 ops=26321845 p=12 *)
Lemma bsim_1804_00 : halts (TM_from_str "1RB0RE_0RC0RG_0LD0LC_1LE0RD_0LF1LB_1LA0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26321861). vm_cast_no_check (eq_refl (Some true)). Qed.
