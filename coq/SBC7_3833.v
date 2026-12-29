(* SBC7_3833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3833_00 : ~halts (TM_from_str "1RB0LF_0LC1RB_0RG0LD_0LE1RE_1LA1LB_0RC---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_0LG0RD_0RE1LE_1RA1RB_0LC---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3833_01 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE0RA_1LE1LC_1LB0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_1LE0LA_1RE1RC_1RB0RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3833_02 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE0RA_1LE1LC_1LB0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_1LE0LA_1RE1RC_1RB0RG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3833_03 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA1RD_1LE0RG_0RD0RF_0RB1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3833_04 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA1RD_1LE1RG_0RD0RF_0RB1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3833_05 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LG0RD_1RE0LC_1LA0RA_1LD---_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1RG0LD_1LE0RC_1RA0LA_1RD---_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3833_06 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RB0RD_1RE0LE_1LA0RC_1LG---_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3833_07 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RB0RD_1RE0LE_1LA0RC_1LG---_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3833_08 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RD0RD_1RE---_1LA0RG_1LA0LF_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3833_09 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RD0RD_1RE---_1LF0RG_1LA0LF_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3833_10 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE0RF_0RA1LF_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE0LF_0LA1RF_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3833_11 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE0RG_0RA1LF_0LC---_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE0LG_0LA1RF_0RC---_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3833_12 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE0RG_0RA1LF_0LC---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE0LG_0LA1RF_0RC---_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3833_13 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RG1LD_1LE0RF_0RA1LF_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LG1RD_1RE0LF_0LA1RF_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3833_14 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RG1LD_1LE0RG_0RA1LF_0LC---_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LG1RD_1RE0LG_0LA1RF_0RC---_0RG1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
