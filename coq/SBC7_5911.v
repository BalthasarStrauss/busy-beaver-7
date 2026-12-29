(* SBC7_5911.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5911) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5911_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LF1LD_0RE0LB_0LB0RF_1RA0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RF1RD_0LE0RB_0RB0LF_1LA0RE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5911_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5911_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LG0LD_0RE---_0RF0LB_1LG0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RG0RD_0LE---_0LF0RB_1RG0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5911_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0LD_0LB0LD_0RF---_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5911_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LB0RC_0LA0RF_1RE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RB0LC_0RA0LF_1LE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5911_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LB0RC_0LA0RF_1RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RB0LC_0RA0LF_1LE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5911_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LB0RC_0LA1RF_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RB0LC_0RA1LF_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5911_07 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LB0RC_1LC1RF_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RB0LC_1RC1LF_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5911_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LB0RF_0LA0RF_1RE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RB0LF_0RA0LF_1LE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5911_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LB0RF_0LA0RF_1RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RB0LF_0RA0LF_1LE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5911_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0LD_1LE0LE_0RF---_1RA1RF_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5911_11 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0LD_1LE0RG_0LB0RF_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5911_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0RD_0LC0LE_1LB0RC_1RE1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5911_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0RD_1LA0LE_1LB0RC_1RE1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_5911_14 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0RD_1RE0LE_1LB0RC_0LC1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.
