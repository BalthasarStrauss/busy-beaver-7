(* SBC7_6614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_00 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_0LE1RD_1LF1RB_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_6614_01 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_0RC0LA_1LF0RA_1RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_6614_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_0RC0LA_1LF1RA_1RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6614_03 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_0RC0RA_1LF0RA_1RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6614_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_0RC0RA_1LF1RA_1RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_05 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_1LB1RB_1LF0LA_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_06 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_1LB1RD_1LF0LA_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6614_07 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RA_1LB1LG_0LF0LE_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0LA_1RB1RG_0RF0RE_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6614_08 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RA_1LB1LG_0LF0LE_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0LA_1RB1RG_0RF0RE_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6614_09 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RA_1RD0LE_0RC1LF_1RC1LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6614_10 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RA_1RD0LE_0RC1LF_1RC1LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_11 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RA_1LE1LE_1RF0LC_1LB0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_12 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RA_1LE1LE_1RF0LC_1LB0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_13 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RA_1LE1LE_1RF0LC_1RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6614_14 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RA_1LE1LE_1RF0LC_1RA0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
