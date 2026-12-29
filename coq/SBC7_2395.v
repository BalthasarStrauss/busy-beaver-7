(* SBC7_2395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2395_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LE_0RC1LD_1LA1LG_0LB1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RE_0LC1RD_1RA1RG_0RB1LB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_2395_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LE_0RC1LD_1LA1LG_0LF1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RE_0LC1RD_1RA1RG_0RF1LB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2395_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LE_0RC1LD_1LA1LG_1LC1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RE_0LC1RD_1RA1RG_1RC1LB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_2395_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LF_1RE0LA_1RB0RD_0RD1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_2395_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LG_1RE0LA_1RB0RD_0RD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2395_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1RG1LE_0RA1RF_0RG1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2395_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RD_0RF0LE_0LG1RD_0RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2395_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_0LE0RA_1RF1RC_0RC1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2395_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_0RF0LC_0RF1RF_0RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2395_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_0RF0LC_0RF1RG_0RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=111011 d1a=111 *)
Lemma sbc7_2395_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RF_1LE1LD_1LA0LD_0LG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LF_1RE1RD_1RA0RD_0RG0LC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_2395_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD---_1LE1LD_1LA0LF_0LD0LG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD---_1RE1RD_1RA0RF_0RD0RG_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2395_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0LG_0LE0RA_---1LF_0RD1LC_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2395_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_0RE1RE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2395_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1LE1RD_0RD0LF_1RA0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
