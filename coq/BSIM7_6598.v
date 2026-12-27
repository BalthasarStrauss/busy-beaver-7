(* BSIM7_6598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311039556680 ops=34796005 p=12 *)
Lemma bsim_6598_00 : halts (TM_from_str "1RB0LE_1LC1RG_1LD0LC_1RA0LC_1RG0RF_1RE---_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796021). vm_cast_no_check (eq_refl (Some true)). Qed.
