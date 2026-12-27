(* BSIM7_5310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65421669495906 ops=33935870 p=12 *)
Lemma bsim_5310_00 : halts (TM_from_str "1RB1RF_0RC1LF_1LD0RB_0LE0LD_1RA1LD_1RB1RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33935886). vm_cast_no_check (eq_refl (Some true)). Qed.
