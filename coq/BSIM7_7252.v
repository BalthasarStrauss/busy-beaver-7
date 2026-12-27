(* BSIM7_7252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52903703026872 ops=24638678 p=12 *)
Lemma bsim_7252_00 : halts (TM_from_str "1RB1LA_1LC0LF_0LD0LC_1RE1RB_1RF1RD_0RA0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24638694). vm_cast_no_check (eq_refl (Some true)). Qed.
