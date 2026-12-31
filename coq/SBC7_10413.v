(* SBC7_10413.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10413) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=011 *)
Lemma sbc7_10413_00 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RB_1LE1RA_0LF0RE_0LA1LD_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10413_01 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RB_1LE1RA_0RE1RF_0LA0LA_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10413_02 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LA_1LE1RA_0LF0RB_0LA0RE_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10413_03 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LF_1LE1RA_0LF0RB_0LA0RE_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10413_04 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE1RD_1RF0RC_0RB0LA_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10413_05 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE1RD_1RF0RC_1RA0LA_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_10413_06 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RF_1LE1RA_0RC0RE_0LA0LC_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_10413_07 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RF_1LE1RA_0RC0RE_0LA0RG_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10413_08 : ~halts (TM_from_str "1RB1LG_1RC---_1LC0RD_1LF0RE_1LB0RF_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RC0LD_1RF0LE_1RB0LF_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10413_09 : ~halts (TM_from_str "1RB1LG_1RC---_1LC0RD_1LF0RE_1LB0RF_0LA0LF_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RC0LD_1RF0LE_1RB0LF_0RA0RF_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_10413_10 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RB_0LA0RE_1RG1RF_1LF0RA_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10413_11 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_0RF0LE_1RF0LC_0LA0RB_1RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_10413_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LE0LD_0RF0LG_0LA0RB_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10413_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LG0LE_1RF1LB_0LA0RC_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LE_1RG0RE_1LF1RB_0RA0LC_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10413_14 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RF_0LA0LE_1RF1LD_0RD1RB_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
