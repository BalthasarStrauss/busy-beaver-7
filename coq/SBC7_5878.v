(* SBC7_5878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5878_00 : ~halts (TM_from_str "1RB0RE_0RC1LG_1RD1LA_0RE0LF_1LF0RF_0LC0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RG_1LD1RA_0LE0RF_1RF0LF_0RC0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5878_01 : ~halts (TM_from_str "1RB0RE_0RC1RA_0RD0RB_1RE1LF_0LD0LA_1LG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5878_02 : ~halts (TM_from_str "1RB0RE_0RC1RA_0RD0RB_1RE1LF_0LD0LD_1LG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5878_03 : ~halts (TM_from_str "1RB0RE_0RC1RA_0RD0RB_1RE1LF_0LD0LF_1LG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_5878_04 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LB1RD_1LE0RA_1LA0LF_0LG1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_5878_05 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RF_1LA1LG_0LA0LC_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5878_06 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1LA_1LE0LC_0RG1RF_0LF1RC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5878_07 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1LA_1LE0LC_0RG1RF_1LD1RC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5878_08 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1LA_1LE0LC_1RG1RF_0LF1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1111 *)
Lemma sbc7_5878_09 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RC_1LB0LF_1RG1RC_1LD1LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5878_10 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RF_0LA0RE_0LC0LC_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5878_11 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RF_0LA0RF_0LC---_0RG0LC_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5878_12 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RF_0LA0RG_0LC---_0RD0LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5878_13 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RF_1LE0LC_1RG1RC_0LF1LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_5878_14 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LB_1LE0RA_1LA0LF_0LG1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
