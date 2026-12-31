(* SBC7_14620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14620_00 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14620_01 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14620_02 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LA1LD_0LE---_1RF0LF_0RA0LD_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14620_03 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LG1LD_1RE0LG_---0RF_1RA0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1RG1RD_1LE0RG_---0LF_1LA0RF_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14620_04 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LG1LD_1RE0LG_---0RF_1RA1LA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1RG1RD_1LE0RG_---0LF_1LA1RA_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14620_05 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RE1LD_1LB0LF_0RD0LA_0RC---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LE1RD_1RB0RF_0LD0RA_0LC---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14620_06 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RE1LD_1RA1LG_1LF1LA_---0LA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LE1RD_1LA1RG_1RF1RA_---0RA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010100 d1a=- *)
Lemma sbc7_14620_07 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RF0LD_1LE0RA_0LB0RD_1RD1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LF0RD_1RE0LA_0RB0LD_1LD1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [1;0;0] [0] [0;1;1;1;0;0] [0;1;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14620_08 : ~halts (TM_from_str "1RB0RC_0LC1LC_---1RD_0RE0RA_1RF0LG_1LE1RA_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14620_09 : ~halts (TM_from_str "1RB0RC_0LC1LC_---1RD_0RE0RA_1RF0LG_1LE1RA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14620_10 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RA0RD_0LE0LG_1LF0LA_0RB1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RC_1LA0LD_0RE0RG_1RF0RA_0LB1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14620_11 : ~halts (TM_from_str "1RB0RC_0LC1LE_0RG1RD_0LB---_0LF0RA_1RC0RD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14620_12 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LG1RD_0LB0RF_1RD0LG_1RA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1RG1LD_0RB0LF_1LD0RG_1LA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14620_13 : ~halts (TM_from_str "1RB0RC_0LC1LF_0LD0RD_0RE1LA_1LA1RG_---0LG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14620_14 : ~halts (TM_from_str "1RB0RC_0LC1LF_0RD1LC_1LF1RE_1RF0LB_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
