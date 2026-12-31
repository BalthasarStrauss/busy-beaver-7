(* SBC7_12136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12136_00 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_0LA0LB_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_1RE0RD_0RA0RB_1LC0LG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12136_01 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_0LA0LB_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_1RE0RD_0RA0RB_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12136_02 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_0LA0LB_1RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_1RE0RD_0RA0RB_1LC1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12136_03 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_0LA0LB_1RC1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_1RE0RD_0RA0RB_1LC1LG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12136_04 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_0LF1LG_1RB0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_1RE0RD_0RF1RG_1LB0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12136_05 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_1RE0RB_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12136_06 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LE0LD_1RE0RB_1RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12136_07 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LA_1LE0LD_0LA0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RA_1RE0RD_0RA0RG_1LC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_12136_08 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LE_1RE0LC_0LB0RA_0RE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;0;1;0] [0;1;0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12136_09 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LE_1RG0LC_0RB0RG_0LB1RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_12136_10 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RC_1LE0RB_0LG0LB_1LE0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_12136_11 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RC_1LE0RB_0LG0LB_1LE0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_12136_12 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RE_1LE---_1RA0RB_1LG0RB_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0LE_1RE---_1LA0LB_1RG0LB_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12136_13 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD---_1LF1LE_1RA0LD_1RG1RB_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12136_14 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1LC_1LF0LE_0RD1LB_1RA0RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
