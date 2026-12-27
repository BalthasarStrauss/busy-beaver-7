(* BSIM7_3385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35337098005314 ops=38748786 p=10 *)
Lemma bsim_3385_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LC0LD_1LA1LE_0RG1LF_1RA1LB_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38748802). vm_cast_no_check (eq_refl (Some true)). Qed.
