(* BSIM7_5013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290820994368845 ops=26892657 p=12 *)
Lemma bsim_5013_00 : halts (TM_from_str "1RB---_1LC1RE_0LA0LD_0LE1LC_1RE0RF_1RB0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26892673). vm_cast_no_check (eq_refl (Some true)). Qed.
