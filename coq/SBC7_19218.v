(* SBC7_19218.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19218) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19218_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD0RD_1LB1RE_1LF0RA_1RG0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD0LD_1RB1LE_1RF0LA_1LG0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19218_01 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LA0RD_0RE1RD_1LE1LB_1LB0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RA0LD_0LE1LD_1RE1RB_1RB0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_19218_02 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LE1LD_0LC1LA_0RF0LA_0RB1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RE1RD_0RC1RA_0LF0RA_0LB1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19218_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LF_0RA1RB_0LC1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RF_0LA1LB_0RC1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19218_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0RD_1LB1RE_1LF0RA_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0LD_1RB1LE_1RF0LA_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19218_05 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0RD_1LB1RE_1LF0RA_1RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0LD_1RB1LE_1RF0LA_1LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19218_06 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LD1LC_1RE1RA_1RF---_0LB1RA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19218_07 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RE1RD_0LF1RC_1LD1RC_---1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0LE1LD_0RF1LC_1RD1LC_---1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19218_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_---0LD_1LE1RF_0LF0RC_1RG1LE_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19218_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LB0LD_1LE0LF_1RB1LF_1RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RB0RD_1RE0RF_1LB1RF_1LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19218_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_0RF0RA_---0LB_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19218_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_0RF0RA_---0LB_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19218_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_1RF0RA_---0LC_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19218_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF0LD_0RE1RB_0LB---_1RF1RA_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19218_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RA0LD_1LE0LB_1LF0LF_0LC1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LA0RD_1RE0RB_1RF0RF_0RC1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
