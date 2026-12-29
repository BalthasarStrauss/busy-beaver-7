(* BSIM7_15256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34725610352 ops=26310037 p=12 *)
Lemma bsim_15256_00 : halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE0LF_1LB0LG_1LE0LG_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26310053). vm_cast_no_check (eq_refl (Some true)). Qed.
