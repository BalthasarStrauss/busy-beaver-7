(* SBC7_20247.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20247) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20247_00 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RA0LD_1LE1LF_1RB1RF_1RG0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20247_01 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RA0LD_1LE1LF_1RB1RF_1RG0LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20247_02 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RA0LD_1LE1LF_1RB1RG_1RA0LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20247_03 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD1LC_0LE0LG_0RF0LG_1RA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD1RC_0RE0RG_0LF0RG_1LA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_20247_04 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB0RD_1RF0RG_0LA1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20247_05 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB0RD_1RF0RG_0LF1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20247_06 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB0RD_1RF0RG_1RB1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_20247_07 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB1LC_1RF0RG_0LB1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20247_08 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB1LC_1RF0RG_0LF1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_20247_09 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB1LC_1RF0RG_1LE1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20247_10 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB1LC_1RF0RG_1RB1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20247_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RB1LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20247_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RE1LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20247_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1RE0LF_0RB0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20247_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
