(* BSIM7_2049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=340443679567 ops=29459239 p=7 *)
Lemma bsim_2049_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1LF_1LE0RA_1RF1LD_1LA0LC_0LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29459255). vm_cast_no_check (eq_refl (Some true)). Qed.
