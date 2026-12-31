(* SBC7_13318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13318_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF0LD_1RE1LB_1RA1RG_0LA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RF0RD_1LE1RB_1LA1LG_0RA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_13318_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RF0LD_0RE1LE_0LF1LG_1RA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_13318_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RF1LD_0RE---_1RG0RA_1RD0LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13318_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RF1RE_1RF0LC_0LG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LF1LE_1LF0RC_0RG0LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13318_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_0LB0RF_0LA1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_0RB0LF_0RA1LB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13318_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RB1RE_1RF0LC_0LB0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LB1LE_1LF0RC_0RB0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13318_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RB1RE_1RG0LF_---1LC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LB1LE_1LG0RF_---1RC_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13318_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0LB_1RE0RG_0RA1RF_0LB0RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13318_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0LC_0LE1LA_1RD0RF_1RG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0RC_0RE1RA_1LD0LF_1LG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13318_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD1LD_0LE0RF_0RA1RG_0LG1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD1RD_0RE0LF_0LA1LG_0RG1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13318_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LE1LD_0LE1RD_1LF0RG_1RC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RE1RD_0RE1LD_1RF0LG_1LC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13318_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG1LA_1RB0RE_0LF0RG_0LA---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RG1RA_1LB0LE_0RF0LG_0RA---_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13318_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RA0RD_0RG0LE_0LF0RE_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LA0LD_0LG0RE_0RF0LE_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13318_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RA0RD_0RG0LE_0LF1LB_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LA0LD_0LG0RE_0RF1RB_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13318_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RA0RD_0RG0LE_0LF1LD_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LA0LD_0LG0RE_0RF1RD_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
