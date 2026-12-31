(* SBC7_9583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9583_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RG0LA_0LB0LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LG0RA_0RB0RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9583_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RE_---0LA_1LF1LB_0LB1LD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LE_---0RA_1RF1RB_0RB1RD_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9583_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD---_1LE1RE_0RG0LF_0LA1LE_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9583_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD---_1LE1RE_0RG0LF_0LA1RF_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=0101 *)
Lemma sbc7_9583_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0LG_0RE0LD_1LF0LD_0LA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD0RG_0LE0RD_1RF0RD_0RA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9583_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RC_1LE0RB_0LA0LF_---0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9583_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RC_1LE0RB_0LA0LF_---0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9583_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD---_1LA1RD_0LF0LD_0LG0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD---_1RA1LD_0RF0RD_0RG0LA_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9583_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD---_1LA1RD_0LF0LD_0LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD---_1RA1LD_0RF0RD_0RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9583_09 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RF_1LB0RC_1LC---_0RC1RG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_9583_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RF_1RE0LD_0LA0RF_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_9583_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RF_1RE0LD_0LA0RF_1RG0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9583_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LA0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9583_13 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LA0RG_1LF1RC_0LA0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9583_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LC0RF_1LF0LG_0LA0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
