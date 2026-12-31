(* SBC7_17908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17908_00 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RD_0LE0RA_1LF0RE_1LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LD_0RE0LA_1RF0LE_1RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17908_01 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RF_0LE---_1LF1RE_1LG0RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LF_0RE---_1RF1LE_1RG0LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17908_02 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RA_0LE---_1LG0LF_0RD0RD_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_1RD1LA_0RE---_1RG0RF_0LD0LD_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17908_03 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RA_0LE---_1LG1LF_1RE1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_1RD1LA_0RE---_1RG1RF_1LE1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17908_04 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RA_0LE---_1LG1LF_1RG0RE_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_1RD1LA_0RE---_1RG1RF_1LG0LE_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17908_05 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RA_0LE---_1LG1LF_1RG1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_1RD1LA_0RE---_1RG1RF_1LG1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17908_06 : ~halts (TM_from_str "1RB0RD_0RC0LE_0LD1RF_1LE0RG_1LB0LA_1RA1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RE_0RD1LF_1RE0LG_1RB0RA_1LA1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17908_07 : ~halts (TM_from_str "1RB0RD_0RC0LE_0LD1RF_1LE0RG_1LB0LA_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RE_0RD1LF_1RE0LG_1RB0RA_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17908_08 : ~halts (TM_from_str "1RB0RD_0RC0LE_0LD1RF_1LE1RG_1LB0LA_1RA1LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RE_0RD1LF_1RE1LG_1RB0RA_1LA1RE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17908_09 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1LA_1LB1LF_1LC0LB_0LG0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RE_1LD1RA_1RB1RF_1RC0RB_0RG0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17908_10 : ~halts (TM_from_str "1RB0RD_0RC0RA_0RD0LE_1LE1RC_0LF1RF_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LA_0LD0RE_1RE1LC_0RF1LF_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17908_11 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17908_12 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1LA_1LB0LC_1LG0RF_1RE1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD1RA_1RB0RC_1RG0LF_1LE1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17908_13 : ~halts (TM_from_str "1RB0RD_0RC1LC_1LA1LD_1RE0LC_---1RF_0RB0RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RC_1RA1RD_1LE0RC_---1LF_0LB0LG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A D [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=001110 d1a=001 *)
Lemma sbc7_17908_14 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RA1LC_0LF0RE_0RC0LD_1LG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1LA1RC_0RF0LE_0LC0RD_1RG---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] [0;0;1] [0;1;1;0] 15000%N. Qed.
