(* BSIM7_708.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206373647210764 ops=34747329 p=12 *)
Lemma bsim_708_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_1RE0LA_0LB0RC_0LD0RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34747345). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116759771614402 ops=34982850 p=12 *)
Lemma bsim_708_01 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1LG_0LF1LE_0RB0LC_1LA0RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34982866). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=245109302706425 ops=35069483 p=10 *)
Lemma bsim_708_02 : halts (TM_from_str "1RB0RA_1LC0LD_1LD0LB_1LE0RE_1LF1LG_1RA0RC_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35069499). vm_cast_no_check (eq_refl (Some true)). Qed.
