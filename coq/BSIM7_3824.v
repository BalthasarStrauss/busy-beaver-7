(* BSIM7_3824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71533005588 ops=25930997 p=12 *)
Lemma bsim_3824_00 : halts (TM_from_str "1RB1LD_1RC0RA_1RD1RG_0RE0LA_1LF0LB_0LF0LD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25931013). vm_cast_no_check (eq_refl (Some true)). Qed.
