(* BSIM7_10209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189611744011622 ops=43743485 p=10 *)
Lemma bsim_10209_00 : halts (TM_from_str "1RB0RG_1LC0RC_1LD0RD_1RE0RC_1RA1LF_0LD0LF_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43743501). vm_cast_no_check (eq_refl (Some true)). Qed.
