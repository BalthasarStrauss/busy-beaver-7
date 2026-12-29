(* BSIM7_12157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241484157428 ops=30000928 p=8 *)
Lemma bsim_12157_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0LD_1LC1LE_0LC1RB_1RG1RA_0LG0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30000944). vm_cast_no_check (eq_refl (Some true)). Qed.
