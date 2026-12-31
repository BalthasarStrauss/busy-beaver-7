(* SBC7_16648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16648_00 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16648_01 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1RG_0LB0RC_0RB0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16648_02 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1RE1RG_0LC---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16648_03 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1RE1RG_1LA---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16648_04 : ~halts (TM_from_str "1RB1RB_1RC0LD_0RD0RG_1LE0RB_0LF0LD_0RG0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=11001 d1=10001 d1a=1 *)
Lemma sbc7_16648_05 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB1RE_---0LE_1LF0RG_1LC1LA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1] [1] [1;1;0;0;1] [1;0;0;0;1] [1;1;1;0;0] [1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16648_06 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB1RE_---1LE_0RF1LF_1RG0LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16648_07 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LD0LA_0RG1LE_0LF1LB_1RD1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RD_1RD0RA_0LG1RE_0RF1RB_1LD1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16648_08 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RE_1LG1LA_0RC1LF_1RC0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD0LE_1RG1RA_0LC1RF_1LC0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16648_09 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RA_0LE0RB_1LF1LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LA_0RE0LB_1RF1RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_16648_10 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB0RG_0RE1LF_0LD1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_16648_11 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB0RG_0RE1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_16648_12 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB0RG_0RF1LF_0LD1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16648_13 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD---_1LE1RG_0LB0RC_0RD0LC_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16648_14 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
