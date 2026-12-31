(* SBC7_14621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14621_00 : ~halts (TM_from_str "1RB0RC_0LC1LF_1LA0RD_0RE0RB_1LA1RG_---0LG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14621_01 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RD0RB_1RE---_1LC1RG_0LE1LB_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RF_1LD0LB_1LE---_1RC1LG_0RE1RB_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E B [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14621_02 : ~halts (TM_from_str "1RB0RC_0LC1LG_0LD1RD_1LE0RA_1LF1LB_1RC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_0RD1LD_1RE0LA_1RF1RB_1LC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14621_03 : ~halts (TM_from_str "1RB0RC_0LC1LG_0LD1RD_1LE0RA_1LF1LB_1RD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_0RD1LD_1RE0LA_1RF1RB_1LD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14621_04 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE1LD_0LE1RD_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LE1RD_0RE1LD_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14621_05 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RF0LD_1LE1LF_0RD0LB_1LC0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LF0RD_1RE1RF_0LD0RB_1RC0LA_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14621_06 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RE1LD_1LB0LF_0RD0LA_0RC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LB_1LE1RD_1RB0RF_0LD0RA_0LC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14621_07 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LE0RD_1RC0RB_1LA1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LC_1RE0LD_1LC0LB_1RA1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14621_08 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LF0RD_1RE0RB_0LB---_1LA1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LC_1RF0LD_1LE0LB_0RB---_1RA1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14621_09 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LF0RD_1RE0RB_0LB1LG_1LA1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LC_1RF0LD_1LE0LB_0RB1RG_1RA1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14621_10 : ~halts (TM_from_str "1RB0RC_0LC1RD_0LG1RD_0RE0RF_0LF1LG_1LC---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14621_11 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RE1LD_1LB0LF_0RD0LA_0RC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LE1RD_1RB0RF_0LD0RA_0LC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14621_12 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LF1RD_1LE0LF_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14621_13 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LF1RD_1LE0RB_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14621_14 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LG0RD_1RE1LB_1LB0RA_---1LC_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_0RG0LD_1LE1RB_1RB0LA_---1RC_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
