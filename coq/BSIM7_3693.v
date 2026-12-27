(* BSIM7_3693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23934707358 ops=25264624 p=8 *)
Lemma bsim_3693_00 : halts (TM_from_str "1RB1LB_0LC0RF_1LD0LC_1LE1LA_1LA1RE_---0RG_0RF1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25264640). vm_cast_no_check (eq_refl (Some true)). Qed.
