(* SBC7_19924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19924_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RE_1LE1RC_0LA---_0LB1LA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LE_1RE1LC_0RA---_0RB1RA_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19924_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RF_1LE0LD_0LA0LA_0RE0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LF_1RE0RD_0RA0RA_0LE0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19924_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LF_---0RE_0LA1LE_0LB0RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RF_---0LE_0RA1RE_0RB0LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_19924_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LC_0LE0LC_1LA---_1RB0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RC_0RE0RC_1RA---_1LB0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_19924_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LC_0LE0LC_1LA---_1RB0LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RC_0RE0RC_1RA---_1LB0RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_19924_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LC_0LE0LC_1LA---_1RB0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RC_0RE0RC_1RA---_1LB0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_19924_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LC_0LE0LC_1LA---_1RG0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RC_0RE0RC_1RA---_1LG0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19924_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RC_1LE0RG_0LA---_0RG1LB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19924_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RB_1RE0LA_0LD---_0RD1LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19924_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RB_1RE0LA_1LD---_0RD1LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19924_10 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RE_1LC---_0RG0LF_0RC1LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19924_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE1RD_0LG0LA_0RF0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19924_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE1RD_0RD0LA_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19924_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE1RD_1RB0LA_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19924_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RC_1LE1LF_1LA---_0LB0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD1LC_1RE1RF_1RA---_0RB0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
