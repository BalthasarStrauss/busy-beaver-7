(* BSIM7_12990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31464300833359 ops=25090043 p=12 *)
Lemma bsim_12990_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_1RC0RF_0RB0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25090059). vm_cast_no_check (eq_refl (Some true)). Qed.
