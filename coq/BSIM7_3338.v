(* BSIM7_3338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6641079220354 ops=38240359 p=8 *)
Lemma bsim_3338_00 : halts (TM_from_str "1RB0LF_1LC1RF_0RE0LD_0LC0LF_0RA1RG_1RE0LB_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38240375). vm_cast_no_check (eq_refl (Some true)). Qed.
