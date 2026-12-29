(* SBC7_7681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7681_00 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD1LG_0RE0LF_1LF0RF_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD1RG_0LE0RF_1RF0LF_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7681_01 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD1LG_0RE0LF_1LF1LB_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD1RG_0LE0RF_1RF1RB_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7681_02 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD1LG_0RE0LF_1LF1LG_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD1RG_0LE0RF_1RF1RG_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7681_03 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD1LG_0RE0LF_1LF1RD_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD1RG_0LE0RF_1RF1LD_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_7681_04 : ~halts (TM_from_str "1RB1LC_0RC1RD_0RD0LD_0LE0LA_1LA1RF_1RG---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0LD0RD_0RE0RA_1RA1LF_1LG---_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_7681_05 : ~halts (TM_from_str "1RB1LC_0RC1RD_0RD0LD_0LE0LA_1LA1RF_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0LD0RD_0RE0RA_1RA1LF_1LG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7681_06 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA1RG_1LE---_1RC0LF_1LG1LE_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7681_07 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LA_1RE1RG_0LC1RF_1LC0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7681_08 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LA_1RE1RG_0LE1RF_1LC0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7681_09 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LA_1RE1RG_1LC1RF_1LC0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_7681_10 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD1RE_0LA0LF_0RA0LF_0LG0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_1RD1LE_0RA0RF_0LA0RF_0RG0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_7681_11 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD1RE_0LA0LF_0RA1LB_0LG0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_1RD1LE_0RA0RF_0LA1RB_0RG0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7681_12 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LA_1RE1LB_1RF1RG_1LC0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7681_13 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LA_1RE1LG_1RF---_1LC0RB_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7681_14 : ~halts (TM_from_str "1RB1LC_0RC1RE_0LD0LA_1RE1RD_1RF1RG_1LC0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
