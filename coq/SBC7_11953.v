(* SBC7_11953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11953_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD---_1LE0RG_1LA1LG_0RD0LG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11953_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD---_1LE0RG_1LA1RF_0RD0LG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11953_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD---_1LE0RG_1LA1RG_0RD1LE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11953_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD---_1RE0RG_1LA1LG_0RD0LG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11953_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LG_0LE1LD_1RE1RF_1LC0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11953_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LG_1RE1LE_1LB0RD_1LF0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RG_1LE1RE_1RB0LD_1RF0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11953_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RA_0LE---_1LG1LF_1LE0RB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LA_0RE---_1RG1RF_1RE0LB_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_11953_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_0LE---_1RA1LE_0RC0LF_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11953_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE1RD_1RC0LF_0LD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=011 *)
Lemma sbc7_11953_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RF_0LE0RD_0LF1LC_1RA0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11953_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RF_1LF0RF_1RG0LD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11953_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LC1RE_1RA---_0LG1RB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11953_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC1LE_---0LG_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11953_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC1LE_---0RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11953_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1LE_0RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
