(* BSIM7_159.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040212099863 ops=41755857 p=12 *)
Lemma bsim_159_00 : halts (TM_from_str "1RB1LC_0LA1RE_0LD1LE_1LA1RD_0LF0RG_---1LB_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41755873). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203957422561 ops=74710906 p=12 *)
Lemma bsim_159_01 : halts (TM_from_str "1RB1LD_0LC1LE_---1LD_1LA0RG_0LB1RF_0RA1RF_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74710922). vm_cast_no_check (eq_refl (Some true)). Qed.
