(* BSIM7_14274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37666024542713 ops=24762182 p=10 *)
Lemma bsim_14274_00 : halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_0RB1LF_0RB1RA_0LC0LF_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24762198). vm_cast_no_check (eq_refl (Some true)). Qed.
