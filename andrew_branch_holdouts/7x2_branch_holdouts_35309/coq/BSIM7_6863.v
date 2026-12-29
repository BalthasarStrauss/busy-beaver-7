(* BSIM7_6863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19878648008 ops=224487191 p=11 *)
Lemma bsim_6863_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1RG---_1RA1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 224487207). vm_cast_no_check (eq_refl (Some true)). Qed.
