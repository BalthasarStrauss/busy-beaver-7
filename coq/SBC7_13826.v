(* SBC7_13826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13826_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1LC---_1LA0LB_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13826_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1RA---_0LB1LF_1RG0LB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LE1RD_1LA---_0RB1RF_1LG0RB_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13826_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RF1LD_0LE0LF_0RB1LD_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13826_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RF1RD_0LE0LF_0RB1LD_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13826_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RG0LD_0LE---_0RF1LB_1LC0RF_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LG0RD_0RE---_0LF1RB_1RC0LF_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13826_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LD1LC_1RE1RA_1RF0RD_1RA1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13826_06 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LF1RD_0RE---_1LC0RA_1LG1LF_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13826_07 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LF1RD_0RE1RC_1LC0RA_1LD1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13826_08 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LF1RD_0RE1RD_1LC0RA_1LD1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13826_09 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RD1RC_0LE1RA_1RF0LC_1LF0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13826_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13826_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13826_12 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13826_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LD1RC_1RB1LE_1LF---_0LB1LC_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RD1LC_1LB1RE_1RF---_0RB1RC_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13826_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LE0RD_1RC1RA_1LF1LE_1RC0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RE0LD_1LC1LA_1RF1RE_1LC0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
