(* SBC7_17375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17375_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RG1RB_0LC---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LG1LB_0RC---_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17375_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_1LC0LA_0LF0RD_0RA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_1RC0RA_0RF0LD_0LA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17375_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LA0LF_0RC0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_1RA0RF_0LC0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17375_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LF0LE_1LF1LD_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RF0RE_1RF1RD_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17375_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1LF1LE_0LA0LG_1RC0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1RF1RE_0RA0RG_1LC0LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17375_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LF_0LF0LB_0LG0LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RF_0RF0RB_0RG0RD_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17375_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_1LF1RF_0LA0LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_1RF1LF_0RA0RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17375_07 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RB_1LA0LG_0LF1RD_0LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1LB_1RA0RG_0RF1LD_0RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_17375_08 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LB0LD_0LA---_0RF0LG_1RG1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RB0RD_0RA---_0LF0RG_1LG1RF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17375_09 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0LG_0LA0RD_1LF0RB_1LC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0RG_0RA0LD_1RF0LB_1RC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17375_10 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA1RB_1LF1RG_0LB---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA1LB_1RF1LG_0RB---_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17375_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17375_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1RF_1LD1LG_0RC0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LF_1RD1RG_0LC0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17375_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA0RD_0LB0LG_1LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA0LD_0RB0RG_1RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17375_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA1LG_0LB0RC_0LA0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA1RG_0RB0LC_0RA0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
