(* SBC7_20204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20204_00 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20204_01 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20204_02 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20204_03 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LA1RD_0RB0RA_---1LF_1RC1LG_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_04 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RA1LD_0LE0RF_1RC0LC_1LC0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20204_05 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE0LD_1LB0RC_0RF0LF_0LD1RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE0RD_1RB0LC_0LF0RF_0RD1LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20204_06 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE0LD_1LB0RC_0RF1RB_0LD1RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE0RD_1RB0LC_0LF1LB_0RD1LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_07 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD0LC_0RE1LA_0LF1RG_1LC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20204_08 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE1RD_0LB0RA_1RA1RF_---1RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [1] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_09 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE---_0RF0LC_0LG1RF_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_10 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0RF_0LB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20204_11 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0RF_0LB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_12 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RB1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_13 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RG_1RC0RF_0LB---_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20204_14 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RG_1RC0RF_0LB---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
