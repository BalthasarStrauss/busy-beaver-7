(* BSIM7_13310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62516477152 ops=22009258 p=12 *)
Lemma bsim_13310_00 : halts (TM_from_str "1RB1LC_1LC0LF_1RE1LD_0LC0LG_1LF0RG_---1LB_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22009274). vm_cast_no_check (eq_refl (Some true)). Qed.
