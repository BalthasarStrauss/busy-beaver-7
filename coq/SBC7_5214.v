(* SBC7_5214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5214_00 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0RD_1LB0LG_0RF1RE_1LF1LD_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_---0LD_1RB0RG_0LF1LE_1RF1RD_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_5214_01 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LB0LD_1LC0RD_1RF---_1RA1RG_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0RB0RD_1RC0LD_1LF---_1LA1LG_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_5214_02 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LB1LD_0LC0LF_1RA0LD_0RF0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0RB1RD_0RC0RF_1LA0RD_0LF0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5214_03 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LB1LD_0LC0RF_1RA0RG_0LD1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0RB1RD_0RC0LF_1LA0LG_0RD1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5214_04 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LB1LD_0LC0RF_1RA1RG_---1RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0RB1RD_0RC0LF_1LA1LG_---1LB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_5214_05 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LB1LD_0LC1LF_1RA0LD_0RG---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0RB1RD_0RC1RF_1LA0RD_0LG---_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5214_06 : ~halts (TM_from_str "1RB0RC_1LA0RE_0RB1LD_0LC1RF_1LG1RF_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_5214_07 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_0LB0LA_1RF---_1RA1RG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_1RD0RC_0RB0RA_1LF---_1LA1LG_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5214_08 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_1RB0LE_1LC1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_1RD0RC_1LB0RE_1RC1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5214_09 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_1RB1LC_1RA1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5214_10 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LG0RD_0RB1LG_0LF1RA_1LE---_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5214_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_---0LD_1LE0LA_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_---0RD_1RE0RA_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5214_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_---0LD_1LE0LA_1RB0LF_1LD1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_---0RD_1RE0RA_1LB0RF_1RD1LG_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5214_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_---0LD_1LE0LD_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_---0RD_1RE0RD_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_5214_14 : ~halts (TM_from_str "1RB0RC_1LA0RF_---0LD_1LE1LG_1RF1LD_1RG0RB_1RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.
