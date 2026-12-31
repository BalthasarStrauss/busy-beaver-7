(* SBC7_14722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14722_00 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0LD_0LC0LG_1LF0RF_1LA0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0RD_0RC0RG_1RF0LF_1RA0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_01 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_1LG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_02 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_03 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_04 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_05 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_06 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14722_07 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF0RC_0RG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF0LC_0LG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14722_08 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF0RG_0RB1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF0LG_0LB1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14722_09 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF1RG_0RB1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF1LG_0LB1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14722_10 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LE1LB_1RF---_1LA0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_11 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1RD_0LE0LF_1LC0RC_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA1LD_0RE0RF_1RC0LC_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14722_12 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RE1LD_0LB1RA_0RF---_0RG0RB_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14722_13 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RE1LD_1LB1LC_1LF0LG_---1RA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1LE1RD_1RB1RC_1RF0RG_---1LA_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14722_14 : ~halts (TM_from_str "1RB0RD_0LC0RF_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
