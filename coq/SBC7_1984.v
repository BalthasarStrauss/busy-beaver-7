(* SBC7_1984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=000110 d1=101110 d1a=101 *)
Lemma sbc7_1984_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB1LD_0LG1LE_0RF0RD_1RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB1RD_0RG1RE_0LF0LD_1LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000110 d1=101110 d1a=101 *)
Lemma sbc7_1984_01 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB1LD_0LG1LE_0RF0RF_1RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB1RD_0RG1RE_0LF0LF_1LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000111 d1=101111 d1a=101 *)
Lemma sbc7_1984_02 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB1LD_1LG1LE_0RF0RF_1RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB1RD_1RG1RE_0LF0LF_1LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_1984_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD---_1LB1LE_0RF0LB_1RG1LF_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD---_1RB1RE_0LF0RB_1LG1RF_0LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1984_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD---_1LB1LE_0RF0LB_1RG1LF_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD---_1RB1RE_0LF0RB_1LG1RF_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_1984_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD---_1LB1LE_1RF0RB_0RD0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD---_1RB1RE_1LF0LB_0LD0LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1984_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD---_1LB1LE_1RF1LE_1LB0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD---_1RB1RE_1LF1RE_1RB0LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1984_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1LD_1LA1RE_0RF---_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1984_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RA0RG_1RG1LE_1LF0LC_0LD---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1984_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RD---_0RE0LF_1LF1RD_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0LD---_0LE0RF_1RF1LD_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1984_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RD1LB_1RC1LE_0RF1LG_0LA1RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0LD1RB_1LC1RE_0LF1RG_0RA1LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1984_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LC_0RE1RD_1RF---_1RG0RD_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1984_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LC_1RF1RE_0RD---_1RG0RE_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1984_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1LG_1LF1RE_0RD1RE_1LC---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA1RG_1RF1LE_0LD1LE_1RC---_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_1984_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LE1LE_1RF0RA_0RG0RE_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RE1RE_1LF0LA_0LG0LE_1LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
