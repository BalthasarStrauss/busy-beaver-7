(* SBC7_19735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19735_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RF_0LA0LG_1LF1RB_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LF_0RA0RG_1RF1LB_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19735_01 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RG_1LA1RD_1LF0LF_1LC1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LG_1RA1LD_1RF0RF_1RC1RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19735_02 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RA_0LA1RE_0LA0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19735_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RA_1LB1LF_---0RF_1LG0LA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LA_1RB1RF_---0LF_1RG0RA_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19735_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RA_1LB1LF_---0RF_1LG0LA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LA_1RB1RF_---0LF_1RG0RA_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19735_05 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RA_1LB1LF_---0RF_1LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LA_1RB1RF_---0LF_1RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19735_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_0LD0LE_1LA0RF_1LC0LG_1RD1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_0RD0RE_1RA0LF_1RC0RG_1LD1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19735_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_0LD0LE_1LA0RF_1LC1LG_1RD1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_0RD0RE_1RA0LF_1RC1RG_1LD1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19735_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RD_0LA0RB_0LF---_1LG0LD_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LD_0RA0LB_0RF---_1RG0RD_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19735_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RD_0LA0RB_0LF---_1LG0LD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LD_0RA0LB_0RF---_1RG0RD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19735_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_1LF0LB_0LA0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_1RF0RB_0RA0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19735_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_1LF0LB_0LA0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_1RF0RB_0RA0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19735_12 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_1LF1LB_1RB0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_1RF1RB_1LB0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19735_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LE_1LG1LB_0RE0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LF_---0RE_1RG1RB_0LE0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19735_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_0LA0RB_0LA0RF_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
