(* SBC7_10504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_10504_00 : ~halts (TM_from_str "1RB1RA_1LC0LF_---0LD_1RD1LE_0LF0RA_1LC1LG_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10504_01 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_1LE0LG_0LF0LD_1LC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10504_02 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LE0LD_0LB0RD_1RA---_0RG1RF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10504_03 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LE0LD_0LB1LC_1RA---_0RG1RF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=1 *)
Lemma sbc7_10504_04 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RE1LD_0LB1RB_0RG0RA_0LC0RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_1LE1RD_0RB1LB_0LG0LA_0RC0LC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1101 d1a=- *)
Lemma sbc7_10504_05 : ~halts (TM_from_str "1RB1RA_1LC0LG_---0RD_1LF1LE_0LD0LB_0RA0RE_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10504_06 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LE0LD_0LB0RD_1LF---_0RA0LB_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10504_07 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB1LE_---1LF_0LD1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB1RE_---1RF_0RD1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10504_08 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB1LE_---1LF_0RF1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB1RE_---1RF_0LF1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10504_09 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB1LE_0LC0LF_1LD0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB1RE_0RC0RF_1RD0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10504_10 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB1LE_0LC0LF_1RE0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB1RE_0RC0RF_1LE0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10504_11 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1RD_0LB1LE_1LF0LD_1RA---_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10504_12 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RD0LB_0LA0RE_1RF1RD_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10504_13 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RD0LB_0LA0RE_1RF1RD_0RD0RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10504_14 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
