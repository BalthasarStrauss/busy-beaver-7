(* SBC7_3946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3946_00 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RE_1LA0RA_0LD0RC_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LE_1RA0LA_0RD0LC_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3946_01 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RE_1LA0RA_0LD0RC_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LE_1RA0LA_0RD0LC_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3946_02 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RE_1LA0RA_0LF0RC_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LE_1RA0LA_0RF0LC_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3946_03 : ~halts (TM_from_str "1RB0LF_1LB1LC_1RD0LD_0LA0RE_1RG0RC_1LC---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1LD0RD_0RA0LE_1LG0LC_1RC---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=1 *)
Lemma sbc7_3946_04 : ~halts (TM_from_str "1RB0LF_1LB1LC_1RD0LD_0LA0RE_1RG1RA_1LC---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1LD0RD_0RA0LE_1LG1LA_1RC---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3946_05 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_1LE1RG_0LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3946_06 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_1LE1RG_0LA0RF_0RD1LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3946_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_1RE0RA_1LA0RD_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_---0LD_1LE0LA_1RA0LD_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3946_08 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_1RE0RA_1LA1LB_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_---0LD_1LE0LA_1RA1RB_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_3946_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_1RE0RA_1LE1LB_1LG0RB_1LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3946_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_0RA0LE_1LA1LG_0LD0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_0LA0RE_1RA1RG_0RD0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=110 d1a=- *)
Lemma sbc7_3946_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_1LC1LA_0RB0RG_0LD---_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=110 d1a=- *)
Lemma sbc7_3946_12 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_1LC1LA_0RB0RG_0LD---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=110 d1a=- *)
Lemma sbc7_3946_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_1LC1LA_0RB0RG_0LD---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3946_14 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RG1RD_0RB1RE_1LA---_1LC1LA_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
