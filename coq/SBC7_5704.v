(* SBC7_5704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5704_00 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RG0LE_1LF---_0RA0LC_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5704_01 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1RE1LE_1RF1RF_0RA0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5704_02 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB0LD_0LF1LE_1RA0LC_0RG1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_03 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB0LF_0RG1RE_0RC0RA_0LD1LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_04 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB0LF_1RG1RE_0RC0RA_0LD1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5704_05 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5704_06 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RB_0LA0LE_1LG1LF_0RC---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD0LB_0RA0RE_1RG1RF_0LC---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5704_07 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RF_1RB0LE_1LA1LC_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5704_08 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RF_1RB0LE_1LD1LC_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5704_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RF_1RB0LE_1LD1LC_1RG0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_10 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_0LD1RE_0RF0RA_1LG0LF_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_11 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_0LD1RE_1RF0RA_0LG0LA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_12 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_0LD1RE_1RF0RA_0LG0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_13 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_0RE1RG_1LF0LE_0LB1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5704_14 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_1RE1RG_0LF0LF_0LB1LF_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
