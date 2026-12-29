(* SBC7_1650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1011 d1a=1 *)
Lemma sbc7_1650_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE1RE_0LC1LB_0RD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE1LE_0RC1RB_0LD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_1650_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RG0LD_0LE---_1LF0RG_1RB1LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LG0RD_0RE---_1RF0LG_1LB1RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_1650_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RG0LD_0LE---_1LF0RG_1RE1LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LG0RD_0RE---_1RF0LG_1LE1RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_1650_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RG0LD_0LE---_1LF1LA_1RB1LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LG0RD_0RE---_1RF1RA_1LB1RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_1650_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RG0LD_0LE---_1LF1LF_1RB1LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LG0RD_0RE---_1RF1RF_1LB1RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_1650_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RG0LD_0LE---_1RD1LF_1RB1LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LG0RD_0RE---_1LD1RF_1LB1RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1650_06 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LD1RD_0RE0LA_1RF1LE_1LB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RA_1RD1LD_0LE0RA_1LF1RE_1RB0LG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1650_07 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LF0RD_0RF0RE_1LB1RE_1RC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RA_1RF0LD_0LF0LE_1RB1LE_1LC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1650_08 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RF0RD_---0LE_1LB1RE_1RE1RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RA_1LF0LD_---0RE_1RB1LE_1LE1LG_0LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_1650_09 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LD1LB_1RE0LE_1LF0RF_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RB_1RD1RB_1LE0RE_1RF0LF_1LA0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_1650_10 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LD1RB_1RE0LE_1LF0RF_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RB_1RD1LB_1LE0RE_1RF0LF_1LA0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1650_11 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD0LB_---1RE_1RA1RF_1RG0RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1650_12 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD0LB_0LA1RE_1RF1RG_0RC0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_1650_13 : ~halts (TM_from_str "1RB0LB_1LC1LC_1LF0RD_1LG1RE_1RF0RD_1LD0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RC_1RF0LD_1RG1LE_1LF0LD_1RD0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1650_14 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LA1RC_1LA1LE_1RD0RF_1RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_0RA1LC_1RA1RE_1LD0LF_1LG1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
