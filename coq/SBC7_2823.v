(* SBC7_2823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_00 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RF_1RE0LE_0RC1LA_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2823_01 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LA1RC_1LG1RE_0LF0RA_1LB0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RB_0RA1LC_1RG1LE_0RF0LA_1RB0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111001 d1a=111 *)
Lemma sbc7_2823_02 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD0LG_1LE1LF_0LA---_0RG0LF_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111100 d1a=1111 *)
Lemma sbc7_2823_03 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD0RE_1LE1LF_0LA---_0RG0LF_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111001 d1a=111 *)
Lemma sbc7_2823_04 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD1RB_1LE1LF_0LA---_0RG0LF_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_05 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RE0LB_0RF1LG_1RA1RD_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_06 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0LF_1RE0LB_1RC1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_07 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RE_1RE0LB_0RF1LG_1RA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_08 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RG_1RE0LB_0RF0LC_1RA1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_09 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RG_1RE0LB_0RF1LC_1RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2823_10 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LF_1RE0LB_1RC0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=000 d1=100 d1a=1 *)
Lemma sbc7_2823_11 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RC_1RE0LA_1RF0RG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LC_1LE0RA_1LF0LG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat G B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_2823_12 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LA1LG_1LG0RE_1RF1RB_0RD---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_0RA1RG_1RG0LE_1LF1LB_0LD---_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_2823_13 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LD1RF_---1RE_1LE0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_2823_14 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LD1RF_1LE0RD_0LF---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.
