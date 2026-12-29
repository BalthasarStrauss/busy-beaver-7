(* SBC7_2319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2319_00 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RF1LD_1LE0LE_0LF0LA_0RA---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0LF1RD_1RE0RE_0RF0RA_0LA---_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2319_01 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD1RC_0LF1LE_0RA0LD_1LA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RD1LC_0RF1RE_0LA0RD_1RA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2319_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD1RD_0LF0RE_1LD0RA_0RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2319_03 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE0RD_---0LE_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE0LD_---0RE_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2319_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE0RD_0RA1LE_0LF0RB_1LA---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2319_05 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE0RD_0RA1LE_0LF0RB_1LA---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2319_06 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE0RD_0RA1LE_0LF0RB_1LA---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2319_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE1LD_0RA---_1RF0LB_1LC0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE1RD_0LA---_1LF0RB_1RC0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2319_08 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE1RD_---1LA_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE1LD_---1RA_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2319_09 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_---1RE_1LA0RA_0LG0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_---1LE_1RA0LA_0RG0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2319_10 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_---1RE_1LA0RA_0LG0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_---1LE_1RA0LA_0RG0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2319_11 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_---1RE_1LA0RA_1RF0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_---1LE_1RA0LA_1LF0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2319_12 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_0LA1RE_1LA1RB_1LD0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_0RA1LE_1RA1LB_1RD0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2319_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD0LD_1LE1RE_0RA0RF_0RD0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2319_14 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD0LD_1LE1RE_0RA0RF_0RD0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.
