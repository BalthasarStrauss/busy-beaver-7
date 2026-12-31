(* SBC7_17678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17678_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RE_1LE0LD_0RF0RF_0LA1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LE_1RE0RD_0LF0LF_0RA1RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17678_01 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LD1LE_0LA0LF_1RB---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0LE_1RD1RE_0RA0RF_1LB---_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17678_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RE_1LB---_0LF0LA_0RF1LA_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LE_1RB---_0RF0RA_0LF1RA_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17678_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE1RA_1LB1LC_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE1LA_1RB1RC_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17678_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0RE_1LD1LE_0LA0LF_0RE---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0LE_1RD1RE_0RA0RF_0LE---_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17678_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0RE_1LD1LE_0LA0LF_1RB---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0LE_1RD1RE_0RA0RF_1LB---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17678_06 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE1LE_1RA1LF_0LD0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LB_0RE1RE_1LA1RF_0RD0RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17678_07 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD---_1LE1RB_0LF0LE_1RB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD---_1RE1LB_0RF0RE_1LB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17678_08 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD---_1LE1RB_0LF0LE_1RB1LA_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD---_1RE1LB_0RF0RE_1LB1RA_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17678_09 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RG1LD_0LE---_0LF0RG_1LA1LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LG1RD_0RE---_0RF0LG_1RA1RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17678_10 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RB1LB_1LA1LE_1RF---_1RC0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_0LB1RB_1RA1RE_1LF---_1LC0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17678_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1RC_1LA1LE_1LF0LF_1LB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1LC_1RA1RE_1RF0RF_1RB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17678_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0LD_0LE---_1LF0RC_1RE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LA0RD_0RE---_1RF0LC_1LE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17678_13 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_0LB0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_0RB0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17678_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_0LB0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_0RB0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
