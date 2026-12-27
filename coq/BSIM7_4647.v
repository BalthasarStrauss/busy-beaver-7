(* BSIM7_4647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33713802815226 ops=22457735 p=10 *)
Lemma bsim_4647_00 : halts (TM_from_str "1RB1RC_1LC1RG_1RD0LB_0RA1RE_0RF1RF_0RC1RD_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22457751). vm_cast_no_check (eq_refl (Some true)). Qed.
