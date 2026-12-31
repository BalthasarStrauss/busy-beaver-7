(* BSIM7_16345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44410461532815 ops=21462954 p=12 *)
Lemma bsim_16345_00 : halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE1LD_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462970). vm_cast_no_check (eq_refl (Some true)). Qed.
