(* SBC7_8419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8419_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RD_1LD0LC_1RB0RF_0RC0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8419_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RF_0RE1LD_0RB0LF_1LG0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_8419_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RF_1LD0LE_0LC0LG_1RA---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LF_1RD0RE_0RC0RG_1LA---_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8419_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_0RG1RE_1RB0LF_---1LC_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_8419_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_1RB1LC_1RD0RF_0LE0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8419_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_1RF1RE_1RB0LF_---1LC_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_8419_06 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_1LG1LE_0LF0RB_1LB0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_1RG1RE_0RF0LB_1RB0LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8419_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LG_1LC0LD_0LD1RF_0LF0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RG_1RC0RD_0RD1LF_0RF0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8419_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LG_1LC0LD_0LF1RE_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RG_1RC0RD_0RF1LE_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8419_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LE0LA_0LF---_1LA0RG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RE0RA_0RF---_1RA0LG_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8419_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0RB0LA_1LF0RD_1RE1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0LB0RA_1RF0LD_1LE1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8419_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_1LE0LA_0LF---_1LA0RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_1RE0RA_0RF---_1RA0LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8419_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RE_0LE0LA_1RG1RF_1LD---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8419_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_0RC0LD_0LA1LE_1RD0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8419_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD---_0LG1RB_0RF0LF_1RG0RB_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
