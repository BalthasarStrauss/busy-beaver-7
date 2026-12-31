(* SBC7_17382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17382_00 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17382_01 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LG_0LF1LE_0LC0LD_0RA---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RG_0RF1RE_0RC0RD_0LA---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17382_02 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1LE0LD_0LA0LF_0LC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD0LA_1RE0RD_0RA0RF_0RC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17382_03 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD0LF_0LB0RC_0RA1LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1LD0RF_0RB0LC_0LA1RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17382_04 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD0RG_1LB0RC_0LG1LF_0RC---_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1LD0LG_1RB0LC_0RG1RF_0LC---_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17382_05 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RC_0RE1LE_1LF0RB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LC_0LE1RE_1RF0LB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17382_06 : ~halts (TM_from_str "1RB1RC_1LA0RC_---1RD_1LE0RC_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_---1LD_1RE0LC_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17382_07 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RA_1LE1RD_1LG1LF_1LE0LE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LA_1RE1LD_1RG1RF_1RE0RE_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17382_08 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RC_0RB0LE_1LA1LF_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LC_0LB0RE_1RA1RF_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17382_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_0RG1LA_0LE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_0LG1RA_0RE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17382_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17382_11 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_0RC---_0LF1RB_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_0LC---_0RF1LB_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17382_12 : ~halts (TM_from_str "1RB1RD_1LC1RD_---0LD_1LE0LF_1RF0RG_1LD1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LD_---0RD_1RE0RF_1LF0LG_1RD1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17382_13 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_0LE0LD_1RB0LF_1RA0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_0RE0RD_1LB0RF_1LA0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17382_14 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RE_0LA0LG_0LF1RF_0LD1LC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LE_0RA0RG_0RF1LF_0RD1RC_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
