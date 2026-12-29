(* SBC7_4356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_4356_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RF_1LE---_1LA1LD_0RA1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD0LF_1RE---_1RA1RD_0LA1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4356_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RG_0RE1RG_1LA---_1LC1LB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4356_02 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RG_1LE0RE_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4356_03 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RG_1LE1RG_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4356_04 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RG_1RE1RG_0LF---_1LC1LB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4356_05 : ~halts (TM_from_str "1RB0LG_0RC0LG_0LD0RE_1RE1LG_1RF---_1LA0RB_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4356_06 : ~halts (TM_from_str "1RB0LG_0RC0LG_0RD0LF_1RE0LA_1LC0RC_1LA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_0LD0RF_1LE0RA_1RC0LC_1RA---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4356_07 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LA_0RE0LE_---1RF_1RG0RC_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_08 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_0RA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_0LA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_09 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_0RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_0LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_10 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_0RA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_0LA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_11 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_0RE---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_0LE---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_12 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_0RE---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_0LE---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_13 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_1RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_1LG---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4356_14 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_1RG---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_1LG---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
