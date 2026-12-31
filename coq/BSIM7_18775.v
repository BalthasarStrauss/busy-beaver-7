(* BSIM7_18775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15058317687235 ops=24846812 p=9 *)
Lemma bsim_18775_00 : halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LC0LB_1LF---_1RG1RB_1RC1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24846828). vm_cast_no_check (eq_refl (Some true)). Qed.
