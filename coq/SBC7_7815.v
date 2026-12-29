(* SBC7_7815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7815_00 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE1LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE1RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7815_01 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE1LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE1RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_7815_02 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE1RB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE1LB_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_7815_03 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0LF0LA_0LG1RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LF_1RE0RD_0RF0RA_0RG1LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7815_04 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0LF0LA_1RB1RG_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LF_1RE0RD_0RF0RA_1LB1LG_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1011 d1a=- *)
Lemma sbc7_7815_05 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_0LA0RE_0RC0LF_1LE1LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7815_06 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LC_1RE0LC_0RA0RF_1RG0LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7815_07 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LE_1RE0LC_0RA0RF_1RG0LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7815_08 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RC_1RE0LF_1LE0RF_0RB1LG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7815_09 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RC_1RE0LF_1LE0RF_0RB1LG_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7815_10 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RC_1RE0LG_1LF0RG_0LA0LA_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7815_11 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RC_1RE0LG_1LF0RG_1RG0LA_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7815_12 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7815_13 : ~halts (TM_from_str "1RB1LC_1RC0LA_0LD1RE_1LG0RE_0RF---_1LC1RB_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7815_14 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD1LF_1RF1RE_1RG1LB_1RB0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
