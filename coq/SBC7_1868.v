(* SBC7_1868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1868_00 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LD0RD_1RE0LF_1LA1RB_0LA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RD0LD_1LE0RF_1RA1LB_0RA0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1868_01 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LF0RD_1RE---_1LA0RA_0LG0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RF0LD_1LE---_1RA0LA_0RG0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1868_02 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LF0RD_1RE---_1LA0RA_0LG0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RF0LD_1LE---_1RA0LA_0RG0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1868_03 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RA1LD_0LE0RB_1RF1LB_1LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1868_04 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE0LD_1LB1LA_1RF---_0RD0RB_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1868_05 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE0LD_1LB1LA_1RF---_0RD1RE_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1868_06 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE0LD_1LB1LA_1RF---_0RD1RE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1868_07 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE1LD_0LB1RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1868_08 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE1LD_0LC0LE_0RF1LB_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1868_09 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE1LD_0RE0LE_0RF1LB_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1868_10 : ~halts (TM_from_str "1RB0LC_0RC---_0LC1LD_1RE0LG_1LF1RE_1RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1868_11 : ~halts (TM_from_str "1RB0LC_0RC---_0LD---_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1868_12 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LF_1LE0RG_0RD1LF_1LC1LA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD0RF_1RE0LG_0LD1RF_1RC1RA_1LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1868_13 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LF_1LE0RG_1RD1LF_1LC1LA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD0RF_1RE0LG_1LD1RF_1RC1RA_1LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1868_14 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0RG_1LE1LG_0LG1RF_1LC0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD0LG_1RE1RG_0RG1LF_1RC0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
