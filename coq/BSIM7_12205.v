(* BSIM7_12205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112586230297647 ops=37822743 p=12 *)
Lemma bsim_12205_00 : halts (TM_from_str "1RB1LE_1RC1RD_0RD1RC_1LA0RF_0LD1LB_0RG1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822759). vm_cast_no_check (eq_refl (Some true)). Qed.
