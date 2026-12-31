(* SBC7_17468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_00 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LG0RD_1LE0RE_0LF1LG_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RG0LD_1RE0LE_0RF1RG_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17468_01 : ~halts (TM_from_str "1RB0LC_1LC0LG_1LF0RD_0LA1RE_1LA0LG_1LE0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RG_1RF0LD_0RA1LE_1RA0RG_1RE0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17468_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB0RG_0RA1LF_0LA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB0LG_0LA1RF_0RA0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_0RG1LE_0RA1LF_0LD1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_0LG1RE_0LA1RF_0RD1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1RG1LE_0RA1LF_0LD1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1LG1RE_0LA1RF_0RD1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE---_1RB0LF_1LG1LB_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE---_1LB0RF_1RG1RB_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RD_1LG0RB_0RG1LF_0LA---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LD_1RG0LB_0LG1RF_0RA---_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17468_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE1RD_0LA0RB_0LG0LF_0RE1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE1LD_0RA0LB_0RG0RF_0LE1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17468_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RA0LD_1LB0LF_0RF1RA_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LA0RD_1RB0RF_0LF1LA_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17468_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0LB_1LA1LG_0RA1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0RB_1RA1RG_0LA1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17468_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0RA_1LA0RC_0RG1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0LA_1RA0LC_0LG1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RA0LD_1LE0LG_1LA0LF_0LC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0LA0RD_1RE0RG_1RA0RF_0RC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17468_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RA0LD_1LE1LG_1LA0LF_0LC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0LA0RD_1RE1RG_1RA0RF_0RC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17468_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17468_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
