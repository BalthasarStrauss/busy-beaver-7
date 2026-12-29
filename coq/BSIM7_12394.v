(* BSIM7_12394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106442255783 ops=38338718 p=12 *)
Lemma bsim_12394_00 : halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1RE0LG_0LF0RB_0RA1LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38338734). vm_cast_no_check (eq_refl (Some true)). Qed.
