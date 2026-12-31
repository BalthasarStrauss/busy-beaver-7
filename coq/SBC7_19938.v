(* SBC7_19938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19938_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LA_1LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RA_1RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19938_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LA_1LC1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RA_1RC1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19938_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LE_1LC0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RE_1RC0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19938_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LE_1LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RE_1RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19938_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF1LD_1LA---_0RF1RE_1RB0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF1RD_1RA---_0LF1LE_1LB0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19938_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF1LD_1LA---_0RF1RE_1RB0LG_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF1RD_1RA---_0LF1LE_1LB0RG_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19938_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LG0LD_1LA1RB_1RF---_1RC1LG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RG0RD_1RA1LB_1LF---_1LC1RG_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19938_07 : ~halts (TM_from_str "1RB1LG_0LC0RF_---0LD_0LE---_1LA1RB_0RG1RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_---0RD_0RE---_1RA1LB_0LG1LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19938_08 : ~halts (TM_from_str "1RB1LG_0LC0RF_---0RD_0LE0LG_1LA0RF_1RE1LA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_---0LD_0RE0RG_1RA0LF_1LE1RA_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19938_09 : ~halts (TM_from_str "1RB1LG_0LC0RF_---0RD_0LE0LG_1LA0RF_1RE1LF_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_---0LD_0RE0RG_1RA0LF_1LE1RF_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19938_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1LD_0LE0LG_1LA0RF_1RE1LF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_---1RD_0RE0RG_1RA0LF_1LE1RF_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19938_11 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0RB_0LE---_1LA1RB_0RG1LF_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RD0LB_0RE---_1RA1LB_0LG1RF_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19938_12 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0RB_0RE0RC_1RF---_1RG1RD_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19938_13 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LE0LD_0LE---_1LA1RB_0RG1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RE0RD_0RE---_1RA1LB_0LG1RF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19938_14 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RD0LB_0LE---_1LA1RB_0RG1LF_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0LD0RB_0RE---_1RA1LB_0LG1RF_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.
