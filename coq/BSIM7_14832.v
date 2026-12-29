(* BSIM7_14832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191689181254 ops=26088353 p=6 *)
Lemma bsim_14832_00 : halts (TM_from_str "1RB0RG_0RC0LB_1RD0LA_1RE0LE_1LF1RA_1LB0LF_0LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26088369). vm_cast_no_check (eq_refl (Some true)). Qed.
