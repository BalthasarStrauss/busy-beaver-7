(* SBC7_3781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3781_00 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RD1RC_1LE1RA_0LA---_0RD1RE_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3781_01 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RF0RD_1RE---_1LA1RG_1RD1LA_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3781_02 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LD0RD_0RE1RC_0RB1RF_1LA---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_3781_03 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RB0RD_1RE1LC_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LB0LD_1LE1RC_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3781_04 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3781_05 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3781_06 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3781_07 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3781_08 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3781_09 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB1RE_0RD1LA_0RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RB1LE_0LD1RA_0LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3781_10 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB1RE_0RD1LA_0RE---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RB1LE_0LD1RA_0LE---_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_3781_11 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3781_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LA0RD_1RE0RG_1LA0RD_1LD---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RA0LD_1LE0LG_1RA0LD_1RD---_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=010011 d1a=01 *)
Lemma sbc7_3781_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LF0RD_1RE0LC_1LA0RB_1LG---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RF0LD_1LE0RC_1RA0LB_1RG---_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3781_14 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_0RE---_0RF0RC_1LB1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
