(* BSIM7_14779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94268194005743 ops=23227247 p=10 *)
Lemma bsim_14779_00 : halts (TM_from_str "1RB0LB_1LC0RF_---0LD_0LE1LF_0LF1LG_1LA1RF_0RB1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23227263). vm_cast_no_check (eq_refl (Some true)). Qed.
