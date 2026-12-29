(* BSIM7_7044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=551444852343 ops=253171833 p=7 *)
Lemma bsim_7044_00 : halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1LE0RD_0LF0LE_1RG1RB_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 253171849). vm_cast_no_check (eq_refl (Some true)). Qed.
