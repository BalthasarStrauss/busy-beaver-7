(* SBC7_14049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RF_1LF0RD_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RF_1LF0RD_1LG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RG_1LF0RD_0LC0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA1LA_1LF0RD_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA1LA_1LF0RD_1LG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA1RA_1LF0RD_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA1RF_0LF0RD_1RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14049_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA1RG_1LF0RD_0LC0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_14049_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LA_1RE0RE_1LF0RA_0RG1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RA_1LE0LE_1RF0LA_0LG1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_14049_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LA_1RE0RE_1LF0RA_1LC1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RA_1LE0LE_1RF0LA_1RC1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14049_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LE1LA_1RF1LA_0RD1LE_---0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14049_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RC0LB_0RA0LD_0LF0RG_---1LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14049_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RE1RB_1RC0LE_1LF1RG_0LD1LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14049_13 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LB1LD_0LE1LF_0RA1LD_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RB1RD_0RE1RF_0LA1RD_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14049_14 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA0LD_1LA1RC_0LC0LF_0RC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA0RD_1RA1LC_0RC0RF_0LC0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
