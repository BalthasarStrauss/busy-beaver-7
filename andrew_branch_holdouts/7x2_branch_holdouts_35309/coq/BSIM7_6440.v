(* BSIM7_6440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=470476920207 ops=125875050 p=6 *)
Lemma bsim_6440_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 125875066). vm_cast_no_check (eq_refl (Some true)). Qed.
