(* BSIM7_17540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=4475132684346 ops=21244225 p=12 *)
Lemma bsim_17540_00 : ~ halts (TM_from_str "1RB0LC_1RC1RA_0LD1RE_0RA1LD_0RA1RF_0RG1RE_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21244241). vm_cast_no_check (eq_refl (Some false)). Qed.
