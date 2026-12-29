(* BSIM7_809.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900273624 ops=1547596 p=12 *)
Lemma bsim_809_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LF_1LF0LC_1RG1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184680168183 ops=1547596 p=12 *)
Lemma bsim_809_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LF_1RF0LC_---1LG_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184680168184 ops=1547596 p=12 *)
Lemma bsim_809_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LF_1RF0LC_1RG1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
