(* BSIM7_13818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18826765425818 ops=22258995 p=7 *)
Lemma bsim_13818_00 : halts (TM_from_str "1RB1LC_0LC---_0LA1RD_1RE0LA_1LA0RF_0RD1RG_0RC1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22259011). vm_cast_no_check (eq_refl (Some true)). Qed.
