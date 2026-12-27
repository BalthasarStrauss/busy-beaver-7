(* BSIM7_7036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557984235783 ops=34103007 p=7 *)
Lemma bsim_7036_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LD0LE_0RC1LG_1LA---_0LD1LE_0RF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
