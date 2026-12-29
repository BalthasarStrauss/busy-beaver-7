(* SBC7_6329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_6329_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LB0RE_1RA0LB_1RG---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LB0RF_1RF0LB_1RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LB1LF_1RA0LB_0RB0RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LB1LF_1RA0LB_0RB1RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RG---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RG---_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RG---_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6329_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_1LG---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_6329_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LD_1RA1LF_0LC0RG_1LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD0RD_1LA1RF_0RC0LG_1RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6329_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD1LD_0LB0RA_1RG0LA_---0LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD1RD_0RB0LA_1LG0RA_---0RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6329_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD1LD_0LB0RA_1RG0LA_---1LC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD1RD_0RB0LA_1LG0RA_---1RC_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6329_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD1LD_0LB0RA_1RG0LA_---1LC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD1RD_0RB0LA_1LG0RA_---1RC_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
