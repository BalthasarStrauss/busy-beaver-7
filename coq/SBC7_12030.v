(* SBC7_12030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12030_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0RB_1RE0LB_0LA1RA_0RB---_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12030_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0RB_1RE0LB_1LA1RA_---0RB_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12030_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG1LD_1LE0RE_1LA0RF_1LA0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RG1RD_1RE0LE_1RA0LF_1RA0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_12030_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LF_1RB0RA_1LC1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12030_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0RB_0RE1LC_1LF1RG_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12030_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RB1LD_1LE1RG_0LF0RC_1LB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0LB1RD_1RE1LG_0RF0LC_1RB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12030_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RB1LD_1LE1RG_0LF1LE_1LB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0LB1RD_1RE1LG_0RF1RE_1RB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12030_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RB1LD_1RE1RA_0LD0RC_---1LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12030_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RB1LD_1RE1RA_1RB0RC_---1LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12030_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RC0LD_0RE1LG_0LF0RA_1LG---_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12030_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RD1LB_1LE1RC_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0LD1RB_1RE1LC_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12030_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RD1LD_0RB1LE_1LF---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0LD1RD_0LB1RE_1RF---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12030_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RD1LD_0RE1LG_1LC0RF_1RA0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0LD1RD_0LE1RG_1RC0LF_1LA0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12030_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_12030_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RF0LD_0RE0LB_1RA---_0LD0LG_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.
