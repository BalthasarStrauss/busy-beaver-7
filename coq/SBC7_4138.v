(* SBC7_4138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4138_00 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LF_1LE1RG_0RC0LF_0LB0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4138_01 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LF_1LE1RG_0RC1LA_0LB0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4138_02 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4138_03 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA1LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4138_04 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4138_05 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RE_1LE1RF_0LB1RA_1LC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4138_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_---1LF_1LG0LC_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_---1RF_1RG0RC_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4138_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_---1LF_1LG0LC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_---1RF_1RG0RC_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4138_08 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_---1LF_1LG0LC_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_---1RF_1RG0RC_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4138_09 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_---1LF_1LG1LB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_---1RF_1RG1RB_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4138_10 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_---1LF_1LG1LB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_---1RF_1RG1RB_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_4138_11 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_0RB1LF_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_0LB1RF_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4138_12 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0RG0LE_1LB0LF_1LD---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=1110 d1a=- *)
Lemma sbc7_4138_13 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RF_1LE1LD_0LA0LB_1RG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LF_1RE1RD_0RA0RB_1LG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4138_14 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_1RE0LF_0LA1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
