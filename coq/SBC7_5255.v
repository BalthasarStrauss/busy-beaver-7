(* SBC7_5255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_5255_00 : ~halts (TM_from_str "1RB0RC_1LC0LG_0LA1RD_1LF1RE_1LF0RA_1LB0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0RA1LD_1RF1LE_1RF0LA_1RB0RE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5255_01 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RE1LD_1RE0LG_---0RF_1RA1RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5255_02 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0LB_1RE0LF_---0RF_1RA0RD_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5255_03 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0LB_1RE0LF_---0RF_1RA0RD_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5255_04 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5255_05 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LF1RD_---0RE_0RC1RF_1LA1RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RF1LD_---0LE_0LC1LF_1RA1LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5255_06 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA0LD_1LE1LD_0LF0LF_0LB0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA0RD_1RE1RD_0RF0RF_0RB0RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5255_07 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA0LD_1LE1LD_0LF0LF_0LB0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA0RD_1RE1RD_0RF0RF_0RB0LE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5255_08 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA0LD_1LE1LD_0LF0LF_1RE0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA0RD_1RE1RD_0RF0RF_1LE0RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5255_09 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RB1LD_1RE1LE_0RA0LF_---1LB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LB1RD_1LE1RE_0LA0RF_---1RB_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5255_10 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1LC_0RF1RE_0LA0RD_1RG0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5255_11 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LE_0RA0LF_---0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RE_0LA0RF_---0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5255_12 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LE_0RA0LF_---1RE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RE_0LA0RF_---1LE_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5255_13 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LE_0RA1LF_---1RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RE_0LA1RF_---1LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5255_14 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LF_0LG0RD_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RF_0RG0LD_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
