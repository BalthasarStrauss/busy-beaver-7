(* SBC7_17903.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17903) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17903_00 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_1RA0LE_1LB0LD_---1LG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_1LA0RE_1RB0RD_---1RG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17903_01 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_1RA0LE_1LB0LE_---1LG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_1LA0RE_1RB0RE_---1RG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17903_02 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0LF_0LG0RA_0RD---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0RF_0RG0LA_0LD---_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17903_03 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0LF_0LG0RA_0RD0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0RF_0RG0LA_0LD0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17903_04 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LF_0LF0RA_1LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RF_0RF0LA_1RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17903_05 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LF_0LG0RA_1LC---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RF_0RG0LA_1RC---_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17903_06 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RD1LD_1RA0LE_0LF0LB_1LD0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0LD1RD_1LA0RE_0RF0RB_1RD0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17903_07 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_0LC0LE_0RA0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_0RC0RE_0LA0RG_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17903_08 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_1LC1LB_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_1RC1RB_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17903_09 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_1LC1LE_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_1RC1RE_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17903_10 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LF_1RD0LB_0RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RF_1LD0RB_0LA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17903_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1LD_1RE1LF_1RG1RB_0LD0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1RD_1LE1RF_1LG1LB_0RD0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17903_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LD_0LE1LF_0RA1LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RD_0RE1RF_0LA1RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17903_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LE0LD_0LC---_0LF0LA_0RG0RF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RE0RD_0RC---_0RF0RA_0LG0LF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17903_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LE0LD_0LC---_0LF0LA_0RG0RF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RE0RD_0RC---_0RF0RA_0LG0LF_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
