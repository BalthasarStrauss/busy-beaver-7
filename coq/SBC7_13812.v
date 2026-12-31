(* SBC7_13812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_00 : ~halts (TM_from_str "1RB0LE_0LC0LA_0RD1LC_1LE0RE_0LF0LG_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_0LD1RC_1RE0LE_0RF0RG_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_01 : ~halts (TM_from_str "1RB0LE_0LC0LA_0RD1RC_1LE0RE_0LF0LG_1RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_0LD1LC_1RE0LE_0RF0RG_1LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_02 : ~halts (TM_from_str "1RB0LE_0LC0LA_0RD1RC_1LE0RE_0LF0LG_1RB1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_0LD1LC_1RE0LE_0RF0RG_1LB1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_03 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_0LE1LB_0RF0LG_1RC1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_0RE1RB_0LF0RG_1LC1RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13812_04 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_0RC1LF_0LF1LF_1RC1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_0LC1RF_0RF1RF_1LC1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13812_05 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_0RC1LF_0LF1LG_1RC---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_0LC1RF_0RF1RG_1LC---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13812_06 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_0RC1LF_0LF1LG_1RC---_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_0LC1RF_0RF1RG_1LC---_1LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13812_07 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_0RC1LG_0LF1LD_1RC---_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_0LC1RG_0RF1RD_1LC---_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13812_08 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_0RC1LG_1LF1LD_1LD---_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_0LC1RG_1RF1RD_1RD---_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_09 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LE0RD_1RC1LB_1RB0LF_1LG---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RE0LD_1LC1RB_1LB0RF_1RG---_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13812_10 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LF1RD_1LE0RD_0RC0LF_1LG---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RA_1RF1LD_1RE0LD_0LC0RF_1RG---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_11 : ~halts (TM_from_str "1RB0LE_0LC0LC_0LA0RD_1LE1RG_0LF---_1RG1LC_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RC_0RA0LD_1RE1LG_0RF---_1LG1RC_0LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13812_12 : ~halts (TM_from_str "1RB0LE_0LC0LC_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RC_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13812_13 : ~halts (TM_from_str "1RB0LE_0LC0LD_1RE0LD_1LE0RC_0RF1LG_1LD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RD_1LE0RD_1RE0LC_0LF1RG_1RD1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13812_14 : ~halts (TM_from_str "1RB0LE_0LC0LD_1RE1LD_0RA0LD_0RF0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
