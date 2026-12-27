(* BSIM7_5662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59374367180947 ops=35776945 p=12 *)
Lemma bsim_5662_00 : halts (TM_from_str "1RB0LB_1LC1LF_0LE1LD_0LC0RA_0RF0LA_1RG---_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35776961). vm_cast_no_check (eq_refl (Some true)). Qed.
