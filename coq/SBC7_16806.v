(* SBC7_16806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_00 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RE0LD_1LE---_1RF0LB_1LC1RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LB_0LE0RD_1RE---_1LF0RB_1RC1LG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16806_01 : ~halts (TM_from_str "1RB1RD_0LC0RC_0RG0RD_0LE---_1RF0LF_0RG0LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_16806_02 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LA1RD_0RE0RF_1LF0RA_0LG---_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C A [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_03 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LE1RD_0RE0LF_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16806_04 : ~halts (TM_from_str "1RB1RD_0LC0RD_0LE1RD_1LE0RG_1RF0LC_1RA0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16806_05 : ~halts (TM_from_str "1RB1RD_0LC0RD_0LE1RD_1LE1RG_1RF0LC_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_06 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16806_07 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RE1LD_0LB1RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_08 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE0RF_1LB1RG_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_09 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE0RF_1LB1RG_0LA---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_10 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE0RF_1LB1RG_0LA---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_11 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE0RF_1LB1RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_12 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE1LB_1LB1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_13 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE1RB_1LB1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16806_14 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LA0RD_1LA0LF_1LC0RC_0LG1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0RA0LD_1RA0RF_1RC0LC_0RG1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
