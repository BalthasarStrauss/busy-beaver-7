(* SBC7_10524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10524_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LE0LD_1LC1LG_0RF---_1RA0RD_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10524_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LG1LD_1LA1LE_0LB0LF_1LE0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0RG1RD_1RA1RE_0RB0RF_1RE0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10524_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LG1LD_1RA1LE_0LB0LF_1LE0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0RG1RD_1LA1RE_0RB0RF_1RE0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_10524_03 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_1LE0LG_0LF0LD_0RC1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10524_04 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_1LE0LG_0LF0LD_1LC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10524_05 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0RD_0LE1LD_0LB1LF_1RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10524_06 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0RD_0LE1LD_0LF1LG_1LC---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10524_07 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF0RC_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF0LC_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10524_08 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1RD1LF_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1LD1RF_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10524_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1RD1LF_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1LD1RF_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10524_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_0LF1LE_1LG0LD_1LC0RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10524_11 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_0LF1LE_1LG0LD_1LE0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10524_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_0LF1LE_1LG0LD_1LE0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10524_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_0LF1LE_1LG0LD_1LE0RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10524_14 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD0RD_1RE0LE_1LF0RA_1LD0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
