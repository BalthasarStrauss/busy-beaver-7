(* SBC7_10047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10047_00 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_1RE1LC_0RF1LF_1RA1RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011001 d1a=011 *)
Lemma sbc7_10047_01 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_0LA0LC_0RA1RG_1LD0RF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011001 d1a=011 *)
Lemma sbc7_10047_02 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_0LA0LC_0RA1RG_1LD0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10047_03 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_0LA0LC_0RF0LG_1LC1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_0RA0RC_0LF0RG_1RC1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10047_04 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_0LA0LC_0RF0RC_1LC1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_0RA0RC_0LF0LC_1RC1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10047_05 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_0LA0LC_0RF0RF_1LC1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_0RA0RC_0LF0LF_1RC1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10047_06 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RD_0RG0RE_0LF0RC_0LA1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_10047_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1LE0RE_0LA0RG_0LD0RC_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10047_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1LE0RE_0LA1RG_0LA0RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10047_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1LE0RE_0LA1RG_1LF0RC_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_10047_10 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1RE0RA_0LA0LG_0LE0RF_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10047_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1RE1RA_1LF0LC_1RD0LG_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10047_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC0LB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC0RB_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10047_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10047_14 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC1LD_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC1RD_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
