(* BSIM7_5199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67635471286576 ops=20971233 p=12 *)
Lemma bsim_5199_00 : halts (TM_from_str "1RB1RA_0RC1RE_0RD1RA_1LE0LA_1LF1RG_0LB0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20971249). vm_cast_no_check (eq_refl (Some true)). Qed.
