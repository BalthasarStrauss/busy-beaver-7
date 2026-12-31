(* SBC7_9022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9022_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RB_0RE1RG_1LD0LF_0LA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9022_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RB_0RE1RG_1LD0LF_0LA---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9022_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RB_0RE1RG_1LD0LF_0LA---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_9022_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA0RC_1LF0LA_---1LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LA_0RA0LC_1RF0RA_---1RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_9022_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA0RC_1LF0LA_---1LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LA_0RA0LC_1RF0RA_---1RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_9022_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA0RE_1LF0LA_---1LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LA_0RA0LE_1RF0RA_---1RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_9022_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA0RE_1LF0LA_---1LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LA_0RA0LE_1RF0RA_---1RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9022_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA1LA_0LA0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9022_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA1LA_0RF0RG_---1LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9022_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA1LD_0LA0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9022_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA1LD_0RD0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9022_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA1LD_0RF0RG_---1LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9022_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1LC0LA_0LA0RF_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9022_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1LC0RG_0LA0RF_0RB1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9022_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1LC0RG_0LA0RF_0RB1LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
