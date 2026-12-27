(* BSIM7_4593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41609885866430 ops=30113308 p=7 *)
Lemma bsim_4593_00 : halts (TM_from_str "1RB1RE_0RC1RB_1LD1RF_0LE0LD_1RA1LD_1RG---_0RA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30113324). vm_cast_no_check (eq_refl (Some true)). Qed.
