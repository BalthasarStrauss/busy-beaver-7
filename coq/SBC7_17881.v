(* SBC7_17881.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17881) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17881_00 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RF0LD_1LE1LB_0LC0LB_0RA---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LF0RD_1RE1RB_0RC0RB_0LA---_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17881_01 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17881_02 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17881_03 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17881_04 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17881_05 : ~halts (TM_from_str "1RB0RC_0LC1LG_0LD1RD_1LE0RA_1LF1LB_1RC1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_0RD1LD_1RE0LA_1RF1RB_1LC1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17881_06 : ~halts (TM_from_str "1RB0RC_0LC1LG_0LD1RD_1LE0RA_1LF1LB_1RD1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_0RD1LD_1RE0LA_1RF1RB_1LD1LF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_17881_07 : ~halts (TM_from_str "1RB0RC_0LC1RF_---1LD_1LE1LA_0RD0LD_0LG1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_---1RD_1RE1RA_0LD0RD_0RG1LG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17881_08 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RA0RD_1RE0LF_1LD0LG_1LE---_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LA0LD_1LE0RF_1RD0RG_1RE---_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17881_09 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF0LD_1LE1LB_0LC0LB_0RA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF0RD_1RE1RB_0RC0RB_0LA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17881_10 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17881_11 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17881_12 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17881_13 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17881_14 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
