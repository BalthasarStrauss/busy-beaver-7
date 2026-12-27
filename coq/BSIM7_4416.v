(* BSIM7_4416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112719691004372 ops=22530218 p=12 *)
Lemma bsim_4416_00 : halts (TM_from_str "1RB0RA_0LC0LB_0RG1RD_1LE1LG_0LB1LF_1LD1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22530234). vm_cast_no_check (eq_refl (Some true)). Qed.
