(* BSIM7_18886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106940815682851 ops=20653199 p=12 *)
Lemma bsim_18886_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LB_0RA1RE_0RF---_1LA1RD_1LG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20653215). vm_cast_no_check (eq_refl (Some true)). Qed.
