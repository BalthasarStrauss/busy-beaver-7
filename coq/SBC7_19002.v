(* SBC7_19002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19002_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RA_0LE0LG_1RD0LF_1LB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LA_0RE0RG_1LD0RF_1RB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19002_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RB_0LE0LD_1RG0LF_1LD1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LB_0RE0RD_1LG0RF_1RD1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19002_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19002_03 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19002_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1LF1RB_---1LG_1LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19002_05 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1LF1RB_---1LG_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19002_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1LF1RB_---1RG_1LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19002_07 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1LF1RB_0LG1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19002_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1LF1RB_1LG1LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19002_09 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1RF1RB_0LG1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19002_10 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LD_1LC1RE_1RF1RB_0RG1LF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19002_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_0LE0RB_0RD1RF_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19002_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_0RE1RG_1LB1RB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19002_13 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1LE0RB_0RD0LF_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19002_14 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1LE0RB_0RD1LB_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
