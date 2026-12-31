(* SBC7_14573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_00 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RA_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LA_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14573_01 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_02 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LB_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14573_03 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14573_04 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RF0LD_1LA---_0LG1RA_0LA0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_1LF0RD_1RA---_0RG1LA_0RA0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14573_05 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RF0LD_1LA---_0LG1RA_0LG0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_1LF0RD_1RA---_0RG1LA_0RG0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_06 : ~halts (TM_from_str "1RB0RB_1LC1LF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14573_07 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA1LD_0LE0LC_1LF1RA_0RE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA1RD_0RE0RC_1RF1LA_0LE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14573_08 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA1LD_0LE0LC_1LF1RA_0RE1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA1RD_0RE0RC_1RF1LA_0LE1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14573_09 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA1LD_0LE0LC_1LF1RA_0RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA1RD_0RE0RC_1RF1LA_0LE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14573_10 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA1LD_0LE0LC_1LF1RA_1RF1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA1RD_0RE0RC_1RF1LA_1LF1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_11 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_12 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LF0RD_1LG0LE_0LC0RF_1RD1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RF0LD_1RG0RE_0RC0LF_1LD1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_13 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LF1RD_---0LE_1RA0LC_0RG1LB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RF1LD_---0RE_1LA0RC_0LG1RB_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14573_14 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LF1RD_1LG0LE_0RF0LC_0RD1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RF1LD_1RG0RE_0LF0RC_0LD1RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
