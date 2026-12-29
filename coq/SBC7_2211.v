(* SBC7_2211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2211_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA0RB_---1LF_1LG1RA_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2211_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA0RB_---1LF_1RG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2211_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA0RB_---1LF_1RG1RA_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_2211_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD---_0LE0RE_1RF0LG_0RG0RC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2211_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB1LG_1RD1LF_0RA0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB1RG_1LD1RF_0LA0LF_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2211_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB1RF_1RC0RF_1LG---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB1LF_1LC0LF_1RG---_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2211_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB1RG_1RD1LF_0RA0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB1LG_1LD1RF_0LA0LF_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2211_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RC_1LA0RE_1RF---_0RG0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2211_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RC_1LA0RE_1RF---_0RG0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2211_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RC_1LA0RE_1RF---_0RG0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_2211_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RC_1LE0RE_1RF0LC_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2211_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RE_1RA0LC_1LB1RF_0RA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2211_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RE_1RD0LC_1LB1RF_0RA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2211_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RF_1LA0RE_1RF---_0RG0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2211_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RF_1LA0RE_1RF---_0RG0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
