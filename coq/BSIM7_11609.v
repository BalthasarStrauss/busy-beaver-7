(* BSIM7_11609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422212616063217 ops=37815293 p=12 *)
Lemma bsim_11609_00 : halts (TM_from_str "1RB1LD_1LC0LF_1RD1LB_1RE0RD_1LA0RA_0LG0RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815309). vm_cast_no_check (eq_refl (Some true)). Qed.
