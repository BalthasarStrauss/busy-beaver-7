(* BSIM7_3950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15481441749736 ops=26124136 p=8 *)
Lemma bsim_3950_00 : halts (TM_from_str "1RB1LC_0LC---_1LF0LD_1RE1LE_1LA0LA_1RG1RF_1LA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26124152). vm_cast_no_check (eq_refl (Some true)). Qed.
