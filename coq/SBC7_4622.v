(* SBC7_4622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4622_00 : ~halts (TM_from_str "1RB0RA_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4622_01 : ~halts (TM_from_str "1RB0RA_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0LD_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0RD_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4622_02 : ~halts (TM_from_str "1RB0RA_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4622_03 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LA---_1LE0LC_0LF1LD_1RG0LE_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_1RA---_1RE0RC_0RF1RD_1LG0RE_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_4622_04 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LB1LD_1LE0RA_1LG0LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_1RB1RD_1RE0LA_1RG0RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4622_05 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LB_0RE0RF_---1LF_1LG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_4622_06 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LB_1LE0RA_1LG0LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD0RB_1RE0LA_1RG0RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4622_07 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LB_1LE0RF_1RA0LC_1LE0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4622_08 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LB_1LE0RF_1RA0LC_1LE1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4622_09 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LB_1LE1RF_1RA0LC_0LB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4622_10 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LB_1LE1RF_1RA0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4622_11 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LG_1LE0RF_1RA0LC_1LE0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4622_12 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LG_1LE1RF_1RA0LC_0LB0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4622_13 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LG_1LE1RF_1RA0LC_0RA0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_4622_14 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0RA_1LE1LB_1LG0LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD0LA_1RE1RB_1RG0RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;0;0] 15000%N. Qed.
