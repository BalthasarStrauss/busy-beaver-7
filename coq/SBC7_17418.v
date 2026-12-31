(* SBC7_17418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17418_00 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD0RF_1LE0LB_1LF1LE_1RA1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1LD0LF_1RE0RB_1RF1RE_1LA1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17418_01 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1RA_---1LE_0LG1LF_1LB0LD_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1LA_---1RE_0RG1RF_1RB0RD_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17418_02 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1RA_---1LE_0LG1LF_1LB0LD_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1LA_---1RE_0RG1RF_1RB0RD_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17418_03 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1RA_---1LE_0LG1LF_1LB0LD_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1LA_---1RE_0RG1RF_1RB0RD_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17418_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LD_1LC0LE_1LF1LA_1RD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1RD_1RC0RE_1RF1RA_1LD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17418_05 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RA_---0RB_0RF1LA_1LF1LA_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LA_---0LB_0LF1RA_1RF1RA_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17418_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_0LA1LE_0LF0RF_0LC1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_0RA1RE_0RF0LF_0RC1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17418_07 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD1RF_1LE---_1LB0LD_0LA1LF_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD1LF_1RE---_1RB0RD_0RA1RF_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17418_08 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0RA_0LE0LB_1RB0LB_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0LA_0RE0RB_1LB0RB_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17418_09 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD1LA_1LE1LF_0LF0LC_0RG0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD1RA_1RE1RF_0RF0RC_0LG0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17418_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LC_1RG1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RC_1LG1RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17418_11 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LF_0LG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RF_0RG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17418_12 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_0LG1LF_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_0RG1RF_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17418_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1RG1LF_0LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1LG1RF_0RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17418_14 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD0RC_1LE1LG_1LF0LB_0LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0RD0LC_1RE1RG_1RF0RB_0RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
