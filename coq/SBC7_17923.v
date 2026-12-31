(* SBC7_17923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17923_00 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_0RE1LG_0RF1LF_1RA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_0LE1RG_0LF1RF_1LA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17923_01 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_1RA0LG_0RF1LF_1RA0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_1LA0RG_0LF1RF_1LA0RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17923_02 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_1RA0LG_0RF1LF_1RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_1LA0RG_0LF1RF_1LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17923_03 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_1RA1LG_0RF1LF_1RA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_1LA1RG_0LF1RF_1LA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_17923_04 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LD1LC_1RA0RB_0RG0RF_1RD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_1RD1RC_1LA0LB_0LG0LF_1LD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_17923_05 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LD1LC_1RA0RB_1RD0RF_1RD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_1RD1RC_1LA0LB_1LD0LF_1LD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17923_06 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RF1LD_0LE0LG_1LA0LB_1LB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LC_0LF1RD_0RE0RG_1RA0RB_1RB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17923_07 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LA0LD_1LE1LF_1LC0RG_---0LB_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LC_1RA0RD_1RE1RF_1RC0LG_---0RB_1LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17923_08 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LD0LB_1LE0LA_1RF1RF_1LC1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1RD0RB_1RE0RA_1LF1LF_1RC1LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17923_09 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD0RF_0LA0LB_0LF---_0LG1RA_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD0LF_0RA0RB_0RF---_0RG1LA_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17923_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LA_0LA0RA_0LF---_1RE1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RA_0RA0LA_0RF---_1LE1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17923_11 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LA_0LA1RE_0LF---_1LG0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RA_0RA1LE_0RF---_1RG0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17923_12 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LA_0LE1RG_1RB1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RA_0RE1LG_1LB1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17923_13 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LA_0LE1RG_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RA_0RE1LG_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17923_14 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LE_0LA0RA_0LF---_1LG1RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RE_0RA0LA_0RF---_1RG1LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
