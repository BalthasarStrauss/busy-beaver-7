(* SBC7_19178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19178_00 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LE0RD_0LE1LB_0RF1LA_1RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1RE0LD_0RE1RB_0LF1RA_1LC1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19178_01 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RB0RD_1RE0RB_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LB0LD_1LE0LB_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19178_02 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RB0RD_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LB0LD_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19178_03 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RB0RD_1RE0RF_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LB0LD_1LE0LF_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19178_04 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RB0RD_1RE1RB_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LB0LD_1LE1LB_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19178_05 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RD1LB_1RE0LA_1RG0RF_0LD---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19178_06 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RD1LB_1RE0LA_1RG1RF_1RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19178_07 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE1LA_0LC1LD_0RF---_1LA1RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE1RA_0RC1RD_0LF---_1RA1LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19178_08 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RG0LD_1RE1LF_1LF1RC_0RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19178_09 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LF0RD_1RE1LC_1RF0RA_1RC1LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19178_10 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE1LD_1LB1LF_0RD---_0RA0LB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE1RD_1RB1RF_0LD---_0LA0RB_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19178_11 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE1LD_1LB1LF_0RD---_0RA0LG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE1RD_1RB1RF_0LD---_0LA0RG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19178_12 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RA1RD_0LE---_1RG0RF_1LB1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19178_13 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RE1LD_1LB1LE_1LF---_1RF0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RG_0LE1RD_1RB1RE_1RF---_1LF0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19178_14 : ~halts (TM_from_str "1RB0RG_0LC0RA_---0LD_1LE1RF_0LF0RC_1RG1LE_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
