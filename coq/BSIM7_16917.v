(* BSIM7_16917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24181053266064 ops=22182478 p=12 *)
Lemma bsim_16917_00 : halts (TM_from_str "1RB1LD_0LC0LB_1RE1RD_1LB---_0RF1RD_1RG0LC_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22182494). vm_cast_no_check (eq_refl (Some true)). Qed.
