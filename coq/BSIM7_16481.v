(* BSIM7_16481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65676854965 ops=21967629 p=8 *)
Lemma bsim_16481_00 : halts (TM_from_str "1RB1LG_0LC0RG_---1LD_1RE1LA_1LF0RD_0RA1LF_0LF1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21967645). vm_cast_no_check (eq_refl (Some true)). Qed.
