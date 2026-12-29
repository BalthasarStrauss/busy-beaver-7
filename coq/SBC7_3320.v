(* SBC7_3320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_3320_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0RE1LG_1RA1LF_0LA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3320_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1LB1LB_1LF1LC_0LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3320_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LG_1LE0RG_0LF0LF_1LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1RG_1RE0LG_0RF0RF_1RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_3320_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RE_0LE0LE_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3320_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RE_0LE0RF_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3320_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RC_1LF0RA_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LC_1RF0LA_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3320_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RC_1LF1LB_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LC_1RF1RB_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3320_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RG_1LF0RA_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LG_1RF0LA_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3320_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RG_1LF1LB_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LG_1RF1RB_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3320_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RG_1LF1LF_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LG_1RF1RF_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_3320_10 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA1LF_0LD0RA_1LE1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3320_11 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD0RA_1RC0RE_1LF0LD_0LG---_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3320_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD0RA_1RC0RE_1LF1LF_0LG---_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_3320_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1RF_1RE0LD_1LA0LD_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_3320_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1RF_1RE0LD_1LA1RC_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.
