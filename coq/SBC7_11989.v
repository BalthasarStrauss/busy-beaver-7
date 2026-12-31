(* SBC7_11989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11989_00 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LD_1RE1LB_0RA0RG_1RC1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_11989_01 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LE0LD_0LE1LF_1RA1LG_0RA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_0RE0RD_0RE1RF_1LA1RG_0LA0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11989_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LD0LC_1RE1LC_---0RA_0RC0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_11989_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_0LE---_1RF1LG_0RA0RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_0RE---_1LF1RG_0LA0LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_11989_04 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_0LE---_1RF1LG_0RA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_0RE---_1LF1RG_0LA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_11989_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_0LE---_1RF1LG_0RA0RF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_0RE---_1LF1RG_0LA0LF_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_11989_06 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RA0LD_1RE1LG_1RB0RA_0RD---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11989_07 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RD0LC_0LE0RA_1LF1LC_0RG---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11989_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RD0LC_0LE0RA_1RA1LC_0RG---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11989_09 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RD0LC_0LE0RA_1RA1LC_0RG---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11989_10 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1RE1LG_1RB0RA_0RD---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11989_11 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_1RE1RF_1RA---_0RB0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11989_12 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_1RE1RF_1RA0RG_0RB0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11989_13 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_1RE1RF_1RD---_0RB0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11989_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LG1LD_1LE0RD_0RF0RB_1RD0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
