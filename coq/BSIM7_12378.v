(* BSIM7_12378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149404614514769 ops=35984297 p=12 *)
Lemma bsim_12378_00 : halts (TM_from_str "1RB1LD_0RC0RD_1LA0LC_1RE0LG_1LF0RA_---1LC_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35984313). vm_cast_no_check (eq_refl (Some true)). Qed.
