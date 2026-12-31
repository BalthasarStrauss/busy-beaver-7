(* SBC7_17422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17422_00 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_1LE1RA_1LF1LC_1LG0LE_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LG0LD_1RE1LA_1RF1RC_1RG0RE_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17422_01 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB0LC_1RD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB0RC_1LD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17422_02 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB1LC_0LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB1RC_0RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17422_03 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB1LC_1RD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB1RC_1LD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17422_04 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RD1RC_1LD1LE_0LA0LF_1LB0LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LD1LC_1RD1RE_0RA0RF_1RB0RD_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17422_05 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RG1RD_1LE0RA_1LB0LF_0LE---_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LG1LD_1RE0LA_1RB0RF_0RE---_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17422_06 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0LD_1LE1LG_0LC1RF_0RA1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF0RD_1RE1RG_0RC1LF_0LA1RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17422_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB0LG_0LF0RA_0LC0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB0RG_0RF0LA_0RC0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17422_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC0LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17422_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17422_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RB_0LC0LE_0RA1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LB_0RC0RE_0LA1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17422_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LE_0LC0LE_0RA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RE_0RC0RE_0LA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17422_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LE_0LC0LE_0RA0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RE_0RC0RE_0LA0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17422_13 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB1LF_0LF0RA_1LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB1RF_0RF0LA_1RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17422_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_1RA0LE_1LB0LE_---1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_1LA0RE_1RB0RE_---1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.
