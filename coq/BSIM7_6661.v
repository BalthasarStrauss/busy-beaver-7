(* BSIM7_6661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41816275251311 ops=21093551 p=12 *)
Lemma bsim_6661_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1LC_0LE1LA_1LF1RE_1LB1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21093567). vm_cast_no_check (eq_refl (Some true)). Qed.
