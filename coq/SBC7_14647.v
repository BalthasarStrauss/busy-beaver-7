(* SBC7_14647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_00 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_01 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_02 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_03 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_04 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1RG1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14647_05 : ~halts (TM_from_str "1RB0RC_1LA1RD_0RE1LA_0LE---_1LG0LF_1RC1LE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_06 : ~halts (TM_from_str "1RB0RC_1LA1RD_0RF1LB_1RE0RB_1RC0LG_1LD---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_07 : ~halts (TM_from_str "1RB0RC_1LA1RD_1LD1LB_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_08 : ~halts (TM_from_str "1RB0RC_1LA1RD_1RF1LB_1RE0RB_1RC0LG_0LG---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_09 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LG1LD_1LA---_1RF0RB_1RG0LA_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_10 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LG1LD_1LA---_1RF0RB_1RG0LA_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14647_11 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LG1LD_1LA---_1RF0RB_1RG0LA_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_14647_12 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LB0LD_0RC1LG_0RA1RF_0LC0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14647_13 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LG1RD_1LE0LB_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14647_14 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RD1RD_1LE1RA_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
