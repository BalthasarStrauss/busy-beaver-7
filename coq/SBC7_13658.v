(* SBC7_13658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13658_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_0RE1LF_0LB1LF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13658_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_0RE1LF_1LD1LF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13658_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_0RE1LF_1LF0LD_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13658_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_0RE1LF_1LF1LF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13658_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_0LE0RA_1LA1LF_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_0RE0LA_1RA1RF_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13658_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_0LE0RC_1LG1LF_0LA1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_0RE0LC_1RG1RF_0RA1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13658_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_0LE0RG_0RA1LF_0LA0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_0RE0LG_0LA1RF_0RA0RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13658_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_0LE0RG_1LA1LF_0LA1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_0RE0LG_1RA1RF_0RA1RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13658_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1LG_1LA0RA_0LC1LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE1RG_1RA0LA_0RC1RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13658_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE0RA_1RG0LF_0RG1LA_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13658_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13658_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13658_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13658_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LE_1LC1RA_1LC1RD_0LB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13658_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
