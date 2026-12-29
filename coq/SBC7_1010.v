(* SBC7_1010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1010_00 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1010_01 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110010 d1a=11 *)
Lemma sbc7_1010_02 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LB1LG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110010 d1a=11 *)
Lemma sbc7_1010_03 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LB1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1010_04 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1010_05 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1010_06 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1010_07 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LE_0RG1RE_1RD1LF_1LA0LG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1010_08 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RB_0LF0LE_1RG0RC_0LG0LD_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LB_0RF0RE_1LG0LC_0RG0RD_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1010_09 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_0LE0LE_1LA1LF_1LG1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LF_0RE0RE_1RA1RF_1RG1LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_1010_10 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RG_1LF0LE_0LG0LC_1RF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1010_11 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RG_1LF0LE_1RB0LC_1RF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_1010_12 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1RG_1LE0LD_0LF0RG_1RB0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=- *)
Lemma sbc7_1010_13 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1RG_1LE0LD_0LF0RG_1RF0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_1010_14 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1RG_1RE0LD_0LF0RG_1RB1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.
