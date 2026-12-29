(* BSIM7_11598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10717158789396 ops=35926971 p=12 *)
Lemma bsim_11598_00 : halts (TM_from_str "1RB1RG_0RC---_1LD1RG_1LE0LC_1RA1LF_1LE0RD_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35926987). vm_cast_no_check (eq_refl (Some true)). Qed.
