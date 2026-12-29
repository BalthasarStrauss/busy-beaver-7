(* SBC7_6143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_00 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RA1LD_1RE0RG_1RG0LB_1RD---_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6143_01 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD0LB_1LE---_1LB1LF_1RG0LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD0RB_1RE---_1RB1RF_1LG0RA_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6143_02 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RE0LD_1LB0RA_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6143_03 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RE0LD_1LB0RA_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_04 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_05 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RF0LD_0LE1RG_1RC1LB_1LD1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_0LF0RD_0RE1LG_1LC1RB_1RD1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_06 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RG0LD_1LE---_1RA0LB_1LC0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_0LG0RD_1RE---_1LA0RB_1RC0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_07 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_08 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_0RG0RD_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_09 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_0RG0RD_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_10 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_0RG0RD_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_11 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_12 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_13 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6143_14 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
