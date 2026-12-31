(* SBC7_19403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19403_00 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE1RD_0RE0RB_1LF0RC_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE1LD_0LE0LB_1RF0LC_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19403_01 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1RD_0RE0LD_1RF1LF_0RG---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19403_02 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1RD_0RE0LD_1RF1RA_0RG---_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19403_03 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1RD_0RE0LD_1RF1RA_0RG---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19403_04 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LA1LD_1RB0LF_0RF---_1LE0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RA1RD_1LB0RF_0LF---_1RE0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_05 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19403_06 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG1LD_1RB---_0RF1LB_1LC1RB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG1RD_1LB---_0LF1RB_1RC1LB_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_07 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RD1RD_1LA0LD_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_08 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RD1RD_1LA0LD_1RF1LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_09 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RE0LD_1LA---_0RF0LB_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LE0RD_1RA---_0LF0RB_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_10 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RE0LD_1LA---_0RF0LB_1LG0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LE0RD_1RA---_0LF0RB_1RG0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_11 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RE0LD_1LA---_1RF0LB_1LC1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LE0RD_1RA---_1LF0RB_1RC1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19403_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RE0LD_1LA---_1RF0LB_1LC1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LE0RD_1RA---_1LF0RB_1RC1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19403_13 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LD0LC_1LA1LG_1RF1LA_1RD1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RD0RC_1RA1RG_1LF1RA_1LD1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19403_14 : ~halts (TM_from_str "1RB1LC_0LC0RF_---1RD_1LE0RA_0RC0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
