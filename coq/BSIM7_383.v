(* BSIM7_383.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83221433495 ops=31438399 p=12 *)
Lemma bsim_383_00 : halts (TM_from_str "1RB1RG_1LC1RA_1RF1RD_0RC0LE_1LA0LC_1LD0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=201262274723 ops=46108573 p=12 *)
Lemma bsim_383_01 : halts (TM_from_str "1RB---_1RC1RG_1RD1LG_0LE0RC_0LF1LE_0LA1LA_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46108589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=83724191132 ops=48019562 p=12 *)
Lemma bsim_383_02 : ~ halts (TM_from_str "1RB1RF_1LC1RE_---1LD_1RE1LC_0RE1RF_1RA1LG_0LE0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 48019578). vm_cast_no_check (eq_refl (Some false)). Qed.
