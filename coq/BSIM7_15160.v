(* BSIM7_15160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=586629959414 ops=25591871 p=9 *)
Lemma bsim_15160_00 : halts (TM_from_str "1RB0LD_0LC1RE_0RG1RD_1LA1RF_0RC0RB_0LA---_0RA1LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25591887). vm_cast_no_check (eq_refl (Some true)). Qed.
