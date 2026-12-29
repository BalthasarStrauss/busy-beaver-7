(* SBC7_068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 68) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_068_00 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_068_01 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LG_1RE0LG_1LF1RA_1RA0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_068_02 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LG1RF_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_068_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RE1LE_1LB1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_068_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_068_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1LF1RB_1LG1LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1RF1LB_1RG1RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_068_06 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LA_0LE0RA_1LB1RE_0RG1LC_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_068_07 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RE_0RE1LF_1LA0LG_1LC0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LE_0LE1RF_1RA0RG_1RC0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_068_08 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LF_1RE0LF_1LC1RA_0LG0RC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_068_09 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LF_1RE1LB_1LD1RA_0LG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_068_10 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LG_1LE1LA_1LC0LD_0LB0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RG_1RE1RA_1RC0RD_0RB0LG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_068_11 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LG_1LE1RF_0LF0LA_1RC1LE_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_068_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LC1LD_1LE0LG_1LA0RF_0RC1RF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RC1RD_1RE0RG_1RA0LF_0LC1LF_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_068_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LG_1LE0LC_1LA0RF_0RG1RF_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RG_1RE0RC_1RA0LF_0LG1LF_1RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_068_14 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0LE0LF_1RF1LD_0RG1RD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
