(* SBC7_15330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15330_00 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RE1LD_0LE1LG_0RF0LB_1LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1LE1RD_0RE1RG_0LF0RB_1RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15330_01 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RE1LD_0LE1RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1LE1RD_0RE1LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15330_02 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RE1LD_0LE1RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1LE1RD_0RE1LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15330_03 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RG0LD_0LE1LG_1LF1LB_0LB0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1LG0RD_0RE1RG_1RF1RB_0RB0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15330_04 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LA1RD_0RE1RE_0RF0LC_1LG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15330_05 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LF0RD_1RE1LB_1LC0RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_0RF0LD_1LE1RB_1RC0LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_06 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_0RF1LB_1RB0LA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_0LF1RB_1LB0RA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_07 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_0RF1LB_1RB0LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_0LF1RB_1LB0RB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_08 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_0RF1LB_1RB0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_0LF1RB_1LB0RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_09 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_0RF1RG_1RB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_0LF1LG_1LB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_10 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_0RF1RG_1RB0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_0LF1LG_1LB0RF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_11 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_1RF1RG_0LF0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_1LF1LG_0RF0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15330_12 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1LD_1RF0RG_0LF0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1RD_1LF0LG_0RF0LA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15330_13 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0RB_0RE0LC_1RC1RF_1RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15330_14 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LC1LD_1LE0LA_1LF0RG_0RE---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RC1RD_1RE0RA_1RF0LG_0LE---_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
