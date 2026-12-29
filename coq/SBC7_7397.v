(* SBC7_7397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_7397_00 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD---_1LE0RE_1RB0LG_1RD1RC_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD---_1RE0LE_1LB0RG_1LD1LC_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7397_01 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE0RG_1RC0LD_0RC1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7397_02 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE0RG_1RC0RA_0RC1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7397_03 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE0RG_1RC1RA_0RC1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7397_04 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE0RG_1RE0RA_0RC1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7397_05 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE1RG_1RC0LD_0RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7397_06 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE1RG_1RC0RA_0RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7397_07 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE1RG_1RC1RA_0RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7397_08 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE1RG_1RE0RA_0RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_7397_09 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RB_1LE0RA_1RB0LC_1RG---_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=101 *)
Lemma sbc7_7397_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RB_1LE0RE_1RB0LC_1RG---_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7397_11 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD1LG_1RE0LE_0RB0RF_1RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD1RG_1LE0RE_0LB0LF_1LE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7397_12 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LF_1RE1LD_0LB0RC_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RF_1LE1RD_0RB0LC_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7397_13 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LF_1RE1LD_0RB0RC_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RF_1LE1RD_0LB0LC_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7397_14 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LF_1RE1LD_1LC0RC_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RF_1LE1RD_1RC0LC_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.
