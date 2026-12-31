(* BSIM7_16449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223543536365 ops=20076390 p=11 *)
Lemma bsim_16449_00 : halts (TM_from_str "1RB0RB_1RC0LD_1LB0RE_1LA1LB_0RF1LA_1LC0RG_1RA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20076406). vm_cast_no_check (eq_refl (Some true)). Qed.
