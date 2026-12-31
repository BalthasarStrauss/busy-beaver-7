(* SBC7_14283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14283_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1RE_1RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14283_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_0LE0LB_1LA0LE_0LC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LG_0RE0RB_1RA0RE_0RC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14283_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1LE1RA_1LA---_0LC0LC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14283_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1LE1RF_1LA---_0LC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14283_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1RE0LF_1LD0RA_1LD1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14283_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1RE0LF_1LD0RA_1LD1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14283_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1LC_0RE1RG_0LE0RF_1LB1LA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14283_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1LE_1LB0RG_1LB0LF_1RC0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14283_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_0LE0LB_1LA0LE_0LC0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LG_0RE0RB_1RA0RE_0RC0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14283_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LC0LD_1LA0RE_1LA0LG_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RC0RD_1RA0LE_1RA0RG_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14283_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LC0LD_1LA0RE_1LA1RG_1LE1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RC0RD_1RA0LE_1RA1LG_1RE1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14283_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LC0LD_1LA1RE_0RB0LC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RC0RD_1RA1LE_0LB0RC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14283_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1LE_0LE0LC_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1RE_0RE0RC_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14283_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RA_---0LE_0RG0LF_1LA1LD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14283_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RD_0LB0LE_1LA0RC_0LG---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LD_0RB0RE_1RA0LC_0RG---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
