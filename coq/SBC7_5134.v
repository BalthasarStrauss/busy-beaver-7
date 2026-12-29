(* SBC7_5134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5134_00 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD0LE_1RA1LD_1LF---_1RF0LG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_0LD0RE_1LA1RD_1RF---_1LF0RG_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5134_01 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD1RA_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5134_02 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD1RA_1RE0LE_0LF1RG_1LD1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5134_03 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD---_0RE1RD_1LE1LF_0LA0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5134_04 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD0LG_---0RE_1LF1RA_1LC0LA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD0RG_---0LE_1RF1LA_1RC0RA_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5134_05 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD0LG_---0RE_1LF1RA_1LC0LF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD0RG_---0LE_1RF1LA_1RC0RF_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5134_06 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD1LE_---0RE_0LF1RF_1RG0LA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD1RE_---0LE_0RF1LF_1LG0RA_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_5134_07 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD0LE_1RE1RF_0LF0RG_1LD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5134_08 : ~halts (TM_from_str "1RB0RC_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5134_09 : ~halts (TM_from_str "1RB0RC_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5134_10 : ~halts (TM_from_str "1RB0RC_0LC---_0LD0LB_1RE1LF_0RF1LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD0RB_1LE1RF_0LF1RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5134_11 : ~halts (TM_from_str "1RB0RC_0LC---_0LD0LB_1RE1LG_0RF1LF_0RG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD0RB_1LE1RG_0LF1RF_0LG0LA_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5134_12 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1RD_0RE0LF_1LF1RA_1LG0RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD1LD_0LE0RF_1RF1LA_1RG0LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5134_13 : ~halts (TM_from_str "1RB0RC_0LC---_0LE1RD_0RE0LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5134_14 : ~halts (TM_from_str "1RB0RC_0LC---_0LE1RD_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
