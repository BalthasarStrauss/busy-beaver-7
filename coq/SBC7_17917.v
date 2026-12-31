(* SBC7_17917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17917_00 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_0RB0LF_0LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17917_01 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17917_02 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17917_03 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RF0LD_1LE0LC_1RC1LG_0RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LF0RD_1RE0RC_1LC1RG_0LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17917_04 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RF0LD_1LE1LC_1RA0LG_---0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LF0RD_1RE1RC_1LA0RG_---0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17917_05 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RG0LD_1LE0LC_1RF1LF_0LC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LG0RD_1RE0RC_1LF1RF_0RC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17917_06 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF0LD_0LE0RC_1LB1LD_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF0RD_0RE0LC_1RB1RD_---1LG_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17917_07 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LD0LC_1RE1LF_0RB0LA_0LE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RD0RC_1LE1RF_0LB0RA_0RE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F A [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17917_08 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RB0RB_0LE0RA_1RA1LF_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0LB0LB_0RE0LA_1LA1RF_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17917_09 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LA0LB_0LG1RE_1RF1RC_1LG1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_1RA0RB_0RG1LE_1LF1LC_1RG1LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17917_10 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD0LD_0LE1RF_1LA1LG_0RC1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_1LD0RD_0RE1LF_1RA1RG_0LC1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17917_11 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LG0LD_0RD1RA_0LF1LF_1LB1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RG0RD_0LD1LA_0RF1RF_1RB1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17917_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LG0LD_0RD1RA_0LF1LF_1LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RG0RD_0LD1LA_0RF1RF_1RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17917_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LG0LD_0RD1RA_0LF1RF_1LB1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RG0RD_0LD1LA_0RF1LF_1RB1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_17917_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LG0LD_0RD1RA_0LF1RF_1LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RG0RD_0LD1LA_0RF1LF_1RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.
