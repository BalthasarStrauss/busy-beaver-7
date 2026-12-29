(* SBC7_4872.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4872) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4872_00 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RD_1RG0LE_1LD0LF_1LE1RD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4872_01 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1LE0LD_1LF0LC_1RG0LE_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4872_02 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1LE0LD_1LF1RG_1RG0LE_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4872_03 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1LE0LD_1LF1RG_1RG0RA_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4872_04 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA0LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA0RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4872_05 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA0LG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA0RG_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4872_06 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=101 *)
Lemma sbc7_4872_07 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RG_0LE0LD_1RF0LC_0RC0LA_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LG_0RE0RD_1LF0RC_0LC0RA_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=011100 d1a=01 *)
Lemma sbc7_4872_08 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0LD_0RE1LA_0LF0LF_1LG0LC_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [0;1;1;1;0;0] [0;0;1;0;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4872_09 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1RE_1LC0LF_0RG0RD_0RD0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4872_10 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1RE_1LC0LF_0RG0RD_1LC0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4872_11 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0LD_1LF1RE_0RA0RC_0RB0LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4872_12 : ~halts (TM_from_str "1RB0RA_1RC0LA_1RD0RA_1RE0LF_0LD1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_4872_13 : ~halts (TM_from_str "1RB0RA_1RC0LA_1RD0RE_1RE0LF_1LD1RA_---0LG_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_4872_14 : ~halts (TM_from_str "1RB0RA_1RC0LA_1RD0RE_1RE0LF_1LD1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
