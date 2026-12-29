(* SBC7_6060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_6060_00 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RG_1LE0RA_0LA0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6060_01 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RG_1LE0RG_0RD0LF_1LB0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6060_02 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RG_1LE0RG_0RD1LA_1LB0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6060_03 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1LE_0RE1LA_1LF1RD_0LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD1RE_0LE1RA_1RF1LD_0RC1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6060_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD---_1LG0RE_1RF0LD_0RC0RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD---_1RG0LE_1LF0RD_0LC0LA_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6060_05 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0LE_0LF1LE_0RA0LC_1RG---_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6060_06 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RA_1LB1LA_1RA1RF_0RC---_1LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6060_07 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RF_---1LE_0RC1LB_1RA1RA_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6060_08 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LC0LD_1RF1LE_0LB1RF_0RE1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RC0RD_1LF1RE_0RB1LF_0LE1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_6060_09 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LE_0LA1RA_1LF0RG_0LC---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_6060_10 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LE_0LA1RA_1LF0RG_0LC---_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6060_11 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LG_1LF0LA_0LD---_0LB1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RG_1RF0RA_0RD---_0RB1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6060_12 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RA_1LE0LD_0LA0LF_---0LB_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LA_1RE0RD_0RA0RF_---0RB_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6060_13 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6060_14 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
