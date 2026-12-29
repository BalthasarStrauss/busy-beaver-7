(* SBC7_7246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7246_00 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LE0RD_1RE---_0LA1RF_0RG0RC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7246_01 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LE0RD_1RE---_0LA1RF_0RG0RC_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7246_02 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LE0RD_1RE---_0LA1RF_0RG0RC_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7246_03 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LF0RD_0RE---_0RC1RG_0LA0RF_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7246_04 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RA0LD_0RE1RF_1LB0RA_0RC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7246_05 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD1LB_0RE0LA_1RA1RF_0RG---_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7246_06 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RF1LD_1LE0RB_0RA0RF_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_1LF1RD_1RE0LB_0LA0LF_0LD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7246_07 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RF1LD_1LE0RB_0RA0RG_0RD---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_1LF1RD_1RE0LB_0LA0LG_0LD---_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7246_08 : ~halts (TM_from_str "1RB1LB_0LC1LG_0LF0RD_1RE---_1LE0RA_1LA0LC_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_0RF0LD_1LE---_1RE0LA_1RA0RC_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7246_09 : ~halts (TM_from_str "1RB1LB_0LC1LG_0LF0RD_1RE1LC_1LC0RA_0LG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_0RF0LD_1LE1RC_1RC0LA_0RG---_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7246_10 : ~halts (TM_from_str "1RB1LB_0LC1LG_0LF0RD_1RE1LC_1LC0RA_0LG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_0RF0LD_1LE1RC_1RC0LA_0RG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7246_11 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RD1LB_0RE0LA_1RA1RF_0RB0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7246_12 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7246_13 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RE1LD_0LE1RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_1LE1RD_0RE1LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7246_14 : ~halts (TM_from_str "1RB1LB_0LC1RB_0RD0RC_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
