(* BSIM7_14356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5879321470353 ops=24452312 p=10 *)
Lemma bsim_14356_00 : halts (TM_from_str "1RB0RA_1RC1RA_1RD0LF_1RE0RG_1LF---_1LB0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24452328). vm_cast_no_check (eq_refl (Some true)). Qed.
