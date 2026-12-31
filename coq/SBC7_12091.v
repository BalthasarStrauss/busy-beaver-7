(* SBC7_12091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12091_00 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE1LD_1LE---_1RF0LB_1LF0RA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE1RD_1RE---_1LF0RB_1RF0LA_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12091_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE1LD_1LE---_1RF1LG_1LC0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE1RD_1RE---_1LF1RG_1RC0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12091_02 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE1LD_1LE0LC_1RF1LG_---0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE1RD_1RE0RC_1LF1RG_---0LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12091_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA0LD_1LE1RE_0RF0RF_0RA0LB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12091_04 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA1LD_0LE0RC_1LB0LE_0LD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LA1RD_0RE0LC_1RB0RE_0RD1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12091_05 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA1LD_0LE0RC_1LB0RF_0LD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LA1RD_0RE0LC_1RB0LF_0RD1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_12091_06 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RD0LB_1RB0RE_1RA0LF_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12091_07 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RD1LD_0LB0RE_1RA1LD_0RD1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12091_08 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB0LE_0RD0RA_0LF0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB0RE_0LD0LA_0RF0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12091_09 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB0RC_1LA0RD_---0RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB0LC_1RA0LD_---0LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12091_10 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB0RC_1LC0RA_0LD0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB0LC_1RC0LA_0RD0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12091_11 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB0RC_1LC0RA_0LD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB0LC_1RC0LA_0RD1LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12091_12 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB0RC_1LC0RA_0LF0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB0LC_1RC0LA_0RF0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12091_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB1LE_1LC0RA_0LF0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB1RE_1RC0LA_0RF0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12091_14 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB1RF_1LC0RA_0LF0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB1LF_1RC0LA_0RF0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
