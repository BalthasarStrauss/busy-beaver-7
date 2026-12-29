(* SBC7_2258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2258_00 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE0RD_1RG1LE_0LF0RA_1LA1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE0LD_1LG1RE_0RF0LA_1RA1RF_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_01 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE1LD_0LB0LG_1RF0LB_1LA1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE1RD_0RB0RG_1LF0RB_1RA1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2258_02 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE1LD_0RE---_0LG0RF_1RB1LE_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE1RD_0LE---_0RG0LF_1LB1RE_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_2258_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_---1RD_0RG1LE_1RE0LF_1LG1LE_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001001 d1=011001 d1a=01 *)
Lemma sbc7_2258_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE0LD_0RB1LA_1RF1RA_1RG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE0RD_0LB1RA_1LF1LA_1LG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0;0;1] [0;1;1;0;0;1] [1;1;1;1;1;1] [0;1] [0;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2258_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE0RB_1LE0RD_0RF0LG_1LG1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE0LB_1RE0LD_0LF0RG_1RG1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1LD_1LC0RF_0RF1LG_1LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1RD_1RC0LF_0LF1RG_1RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1LD_1LC1RF_1RF1LG_0RD1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1RD_1RC1LF_1LF1RG_0LD1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RB_1LC0RF_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LB_1RC0LF_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_2258_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RB_1LE1RF_1LF---_1LG0LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LB_1RE1LF_1RF---_1RG0RF_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2258_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RB_1LE1RG_1LF---_1LA0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LB_1RE1LG_1RF---_1RA0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RD_1LE0RB_0RG1LF_0LA---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LD_1RE0LB_0LG1RF_0RA---_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RD_1LE0RB_0RG1LF_0LA---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LD_1RE0LB_0LG1RF_0RA---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2258_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RD_1LF0RB_0RF1LE_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LD_1RF0LB_0LF1RE_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2258_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RD_1LG0RB_0RG1LF_0LA---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LD_1RG0LB_0LG1RF_0RA---_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
