(* BSIM7_12078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4142803280674 ops=20089777 p=12 *)
Lemma bsim_12078_00 : halts (TM_from_str "1RB0RF_0RC0RA_0RD0LE_1LE0RG_1LF0LC_1RA0LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20089793). vm_cast_no_check (eq_refl (Some true)). Qed.
