(* SBC7_8319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8319_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LE0LC_0LF0RA_1RG0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RE0RC_0RF0LA_1LG0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_8319_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RF_---0LE_1RB0LG_1RA0LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LF_---0RE_1LB0RG_1LA0RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_8319_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RF_---0LE_1RB0LG_1RE0LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LF_---0RE_1LB0RG_1LE0RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8319_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0LE0LC_0LF0RA_1RB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0RE0RC_0RF0LA_1LB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8319_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0LE0LC_0LF0RF_1RB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0RE0RC_0RF0LF_1LB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8319_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0LE0LC_1LF0RA_0RF0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0RE0RC_1RF0LA_0LF0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8319_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB0RA_0LE0RG_0LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RB0LA_0RE0LG_0RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_8319_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB0RA_0LE1LE_0LC0LF_1LE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RB0LA_0RE1RE_0RC0RF_1RE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8319_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB0RA_1RA0LE_0LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RB0LA_1LA0RE_0RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_8319_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0LA_0LB0LE_1LG1LF_0RD---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0RA_0RB0RE_1RG1RF_0LD---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8319_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0RD_1LF1RE_1RG0RD_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_8319_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0RF_0RG0LE_1RG0LF_1RA1LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8319_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LD_1LF1RE_1RG0RD_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8319_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LF_1RB1LE_1LC0LE_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RF_1LB1RE_1RC0RE_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8319_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LF_1RB1LE_1LC0LE_---0LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RF_1LB1RE_1RC0RE_---0RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.
