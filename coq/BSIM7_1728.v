(* BSIM7_1728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=586598732550 ops=25591871 p=9 *)
Lemma bsim_1728_00 : halts (TM_from_str "1RB0LD_0LC1RE_0RG1RD_1LA1RF_0RC0RB_0LG---_0RA0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25591887). vm_cast_no_check (eq_refl (Some true)). Qed.
