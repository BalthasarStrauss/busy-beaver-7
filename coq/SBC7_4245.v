(* SBC7_4245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4245_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RG_1LE0RB_0LA1RC_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4245_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RG_1LE0RB_0LA1RC_1LE0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4245_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_0LF0LE_0LG1LF_1LA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LA_0RF0RE_0RG1RF_1RA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4245_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_0LF0LE_1RG1LF_1LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LA_0RF0RE_1LG1RF_1RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_4245_04 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_0LG0LE_0RC0LF_1LD---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_4245_05 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_0RD0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_4245_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_0RD0LG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_4245_07 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_0RD1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_4245_08 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_0RD1LG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4245_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_1LG1RE_0LC1LA_1LE1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LB_1RG1LE_0RC1RA_1RE1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4245_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RD_1LA1LD_---0LF_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LD_1RA1RD_---0RF_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4245_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RG_1LA1LD_---0LF_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LG_1RA1RD_---0RF_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4245_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_1LA1LD_---0LF_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RA_1RA1RD_---0RF_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4245_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LE_1LA1LD_---0LF_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RE_1RA1RD_---0RF_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4245_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RC_0LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LC_0RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
