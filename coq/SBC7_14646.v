(* SBC7_14646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_00 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_01 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_02 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_03 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_04 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_05 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_06 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_07 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_08 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_09 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_10 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_11 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_12 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_13 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14646_14 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
