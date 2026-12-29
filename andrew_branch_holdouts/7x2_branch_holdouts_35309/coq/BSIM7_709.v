(* BSIM7_709.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124062578 ops=1507563 p=12 *)
Lemma bsim_709_00 : halts (TM_from_str "1RB1LD_1LC0RB_0RE0RA_0LE0LF_1LA1RB_1LD0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122941502 ops=1507563 p=12 *)
Lemma bsim_709_01 : halts (TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_0LD0LF_1LE0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682730614 ops=1507563 p=12 *)
Lemma bsim_709_02 : halts (TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_1RC0LF_1LE0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
