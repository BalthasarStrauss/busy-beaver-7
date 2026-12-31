(* SBC7_11178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_00 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RG_1LB1RF_0LA1LB_0RA1RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_01 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RG_1LB1RF_0LA1LB_0RA1RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_02 : ~halts (TM_from_str "1RB1RC_1RC0LF_0LC1RD_1RE---_1LB1RG_0LA1LB_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_03 : ~halts (TM_from_str "1RB1RC_1RC0LF_0LC1RD_1RE---_1LB1RG_0LA1LB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_04 : ~halts (TM_from_str "1RB1RC_1RC0LF_0LC1RD_1RE---_1LB1RG_0LA1LB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_05 : ~halts (TM_from_str "1RB1RC_1RC0LF_0LC1RD_1RE---_1LB1RG_0LA1LB_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11178_06 : ~halts (TM_from_str "1RB1RC_1RC0LF_0LD0RG_0LF0RE_0RC---_1LB1RF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_11178_07 : ~halts (TM_from_str "1RB1RC_1RC0LF_0LD0RG_1RE1LE_1RF1LF_0LC0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_0RD0LG_1LE1RE_1LF1RF_0RC0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11178_08 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RA_1LB1LE_1LG1RB_---0LC_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11178_09 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RE_1RG1LA_0RG1LA_---1LD_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_10 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RG_1LB1RE_0RA1RD_0LA1LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_11 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RG_1LB1RE_0RA1RD_0LA1LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11178_12 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD0RE_1LE1RG_0LG1LA_---1LE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11178_13 : ~halts (TM_from_str "1RB1RC_1RC0LG_0LC1RD_1LE---_1LB1RF_0RA1RE_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_11178_14 : ~halts (TM_from_str "1RB1RC_1RC0LG_0LD---_1LG0RE_1RF0LD_0RC0RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_0RD---_1RG0LE_1LF0RD_0LC0LA_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
