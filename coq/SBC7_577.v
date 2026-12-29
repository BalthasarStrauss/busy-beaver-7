(* SBC7_577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_577_00 : ~halts (TM_from_str "1RB---_1LB1RC_0LE0RD_1LE0RA_0LF0LC_1RA0LG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0RE0LD_1RE0LA_0RF0RC_1LA0RG_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_577_01 : ~halts (TM_from_str "1RB---_1LB1RC_0LG0LD_0RA0RE_1RF0LC_1LC0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0RG0RD_0LA0LE_1LF0RC_1RC0LA_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_577_02 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RB_1LE0LA_1LF0LF_0LG1LD_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LB_1RE0RA_1RF0RF_0RG1RD_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_577_03 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RB_1LE0RA_0LF0RD_0LG0LE_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_577_04 : ~halts (TM_from_str "1RB---_1LB1RC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_577_05 : ~halts (TM_from_str "1RB---_1LB1RC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_577_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_577_07 : ~halts (TM_from_str "1RB---_1LB1RC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_577_08 : ~halts (TM_from_str "1RB---_1LB1RC_0RE0LD_0LG0LC_1RF0RC_1RD0RG_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_577_09 : ~halts (TM_from_str "1RB---_1LB1RC_0RF0LD_0LE0RE_1RC1LG_1LD1RC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LF0RD_0RE0LE_1LC1RG_1RD1LC_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_577_10 : ~halts (TM_from_str "1RB---_1LB1RC_0RF0LD_0LG0RE_1RC1LF_1LG0LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LF0RD_0RG0LE_1LC1RF_1RG0RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_577_11 : ~halts (TM_from_str "1RB---_1LB1RC_0RF1LD_0LE0RC_1RC0LC_0LA1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_577_12 : ~halts (TM_from_str "1RB---_1LB1RC_0RF1LD_0LE0RC_1RC0LC_1LD1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_577_13 : ~halts (TM_from_str "1RB---_1LB1RC_0RF1LD_0LE0RC_1RC0LC_1LE1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_577_14 : ~halts (TM_from_str "1RB---_1LB1RC_0RG0RD_1LE---_0LF1RC_0RA1LG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
