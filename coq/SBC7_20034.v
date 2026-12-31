(* SBC7_20034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20034_00 : ~halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE1RE_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RB_1RF1RD_1LE1LE_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_01 : ~halts (TM_from_str "1RB1RB_0LC1RC_0RF1LD_0LE0LG_1LA0LB_1LB1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LC_0LF1RD_0RE0RG_1RA0RB_1RB1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20034_02 : ~halts (TM_from_str "1RB1RB_0LC1RC_1LE0RD_1RC0RB_1LA1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LC_1RE0LD_1LC0LB_1RA1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20034_03 : ~halts (TM_from_str "1RB1RB_0LC1RC_1LF0RD_1RE0RB_0LB---_1LA1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LC_1RF0LD_1LE0LB_0RB---_1RA1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20034_04 : ~halts (TM_from_str "1RB1RB_0LC1RC_1LF0RD_1RE0RB_1LF---_1LA1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LC_1RF0LD_1LE0LB_1RF---_1RA1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_05 : ~halts (TM_from_str "1RB1RB_0LC1RD_1LE0LD_1RC0RG_1RF0LE_0RB1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_06 : ~halts (TM_from_str "1RB1RB_0LC1RE_---1LD_1RE0LF_0RG1LD_1LA0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_---1RD_1LE0RF_0LG1RD_1RA0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_07 : ~halts (TM_from_str "1RB1RB_0LC1RE_---1LD_1RE0LF_0RG1RB_1LA0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_---1RD_1LE0RF_0LG1LB_1RA0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_20034_08 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RF0LD_1LA0LF_1RC---_0RG0RB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_09 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RA_1LA0LB_0RG0LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LA_1RA0RB_0LG0RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_10 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RA_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LA_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_11 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RA_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LA_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_12 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RC_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LC_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_13 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RC_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LC_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20034_14 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RF_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LF_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
