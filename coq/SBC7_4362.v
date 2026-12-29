(* SBC7_4362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4362_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_1RC0LG_0RF0RA_0LG---_1LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4362_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_1RC0LG_1LF0RA_1LD---_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4362_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_1RC0LG_1LF0RA_1LD---_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4362_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_1RC0LG_1LF0RA_1LD---_1LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4362_04 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_1RC0LG_1RF0RA_1LE---_1LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4362_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0RF_0LC0LD_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0LF_0RC0RD_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4362_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0RF_1LB0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0LF_1RB0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4362_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0RF_1LC0LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0LF_1RC0RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4362_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0RF_1RC0LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0LF_1LC0RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4362_09 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0RF_1RC0LD_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0LF_1LC0RD_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_4362_10 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD---_1RE0LE_1RF0RA_1LA1RE_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD---_1LE0RE_1LF0LA_1RA1LE_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G G (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4362_11 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0LB_1LE1RA_---1LF_0LA1LD_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4362_12 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0LB_1LE1RA_---1LF_0LA1LD_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4362_13 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RB_0RE0RA_0LF0LD_1LA---_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4362_14 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RB_0RE0RA_0LF0LF_1LA---_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
