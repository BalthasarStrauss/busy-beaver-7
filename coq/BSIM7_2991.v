(* BSIM7_2991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10828490495335 ops=28496260 p=12 *)
Lemma bsim_2991_00 : halts (TM_from_str "1RB0LE_1LC0RA_0LG1LD_1RA0RD_1LA0LF_1LC0LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28496276). vm_cast_no_check (eq_refl (Some true)). Qed.
