(* BSIM7_17463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30107996447180 ops=21189231 p=12 *)
Lemma bsim_17463_00 : halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RE1RD_1RF1RC_1RG0RG_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21189247). vm_cast_no_check (eq_refl (Some true)). Qed.
