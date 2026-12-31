(* SBC7_14819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14819_00 : ~halts (TM_from_str "1RB0RE_0LC1RD_0RA0RD_1LE0RB_0LF0RA_0LG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14819_01 : ~halts (TM_from_str "1RB0RE_0LC1RD_0RA0RD_1LE0RE_0LF0RA_0LG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14819_02 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LE1LA_1RE1RF_0RB1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14819_03 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LE1LA_1RE1RF_0RB1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_14819_04 : ~halts (TM_from_str "1RB0RE_0LC1RD_1RE0LD_0RE1LF_1RA0RG_0LB0RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14819_05 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD1RC_1RB0LC_1LF1RG_---1RE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14819_06 : ~halts (TM_from_str "1RB0RE_0LC1RE_1RB0LD_1LC1RD_1RF1RG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14819_07 : ~halts (TM_from_str "1RB0RE_0LC1RE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14819_08 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LF1RD_1LE0RB_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14819_09 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RD1RD_1LE0LF_1LC0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14819_10 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RE1RD_1LE0LC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14819_11 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RF0LD_0LE1RG_1RF1LB_1LD0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_0LF0RD_0RE1LG_1LF1RB_1RD0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14819_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LB_1RE0LD_0RB1LD_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14819_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0LF---_0RG0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14819_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0LF---_0RG1LC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
