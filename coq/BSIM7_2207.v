(* BSIM7_2207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117687571376 ops=31111309 p=12 *)
Lemma bsim_2207_00 : halts (TM_from_str "1RB1RC_1LC1RD_0RD1LB_---0RE_1RG1LF_0LE1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111325). vm_cast_no_check (eq_refl (Some true)). Qed.
