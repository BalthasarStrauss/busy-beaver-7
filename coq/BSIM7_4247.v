(* BSIM7_4247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76455461469256 ops=31939138 p=12 *)
Lemma bsim_4247_00 : halts (TM_from_str "1RB0LF_0RC1LB_1LB0RD_1RE0LG_1RF---_1LA1LF_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31939154). vm_cast_no_check (eq_refl (Some true)). Qed.
