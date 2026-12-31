(* BSIM7_18279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60328417189037 ops=21416120 p=12 *)
Lemma bsim_18279_00 : halts (TM_from_str "1RB1LC_1RC0RE_1LA1RD_---0LA_1RG1RF_0RG1RF_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21416136). vm_cast_no_check (eq_refl (Some true)). Qed.
