(* BSIM7_9697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=316659449464425 ops=34619662 p=12 *)
Lemma bsim_9697_00 : halts (TM_from_str "1RB0LC_1LC0LD_1RE1LA_0LF1LB_1RG1RF_---0RG_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34619678). vm_cast_no_check (eq_refl (Some true)). Qed.
