(* BSIM7_5158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441749489135 ops=29850333 p=12 *)
Lemma bsim_5158_00 : halts (TM_from_str "1RB1LE_1RC1RB_0RD0RF_1LE0RF_1LA1LD_1RG0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.
