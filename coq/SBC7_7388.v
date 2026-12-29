(* SBC7_7388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_7388_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_0RF0RE_0RD1RE_1LF1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0RB_0LF0LE_0LD1LE_1RF1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7388_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1LF0RE_0RC---_1LG1RF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0RB_1RF0LE_0LC---_1RG1LF_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7388_02 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1RF0RE_0RC---_1LG1RF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0RB_1LF0LE_0LC---_1RG1LF_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7388_03 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1RF0RE_0RD0LF_1LC0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7388_04 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1RF0RE_0RD0RD_1LC0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7388_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0RE_1RF0RB_1LG1RD_0RE---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0LE_1LF0LB_1RG1LD_0LE---_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_7388_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LD_0LF0RE_0RF---_1LB0RA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RD_0RF0LE_0LF---_1RB0LA_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7388_07 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LD_0LF0RE_0RF---_1LB0RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RD_0RF0LE_0LF---_1RB0LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_7388_08 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LF_0RE0RD_1LB0RA_0LE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RF_0LE0LD_1RB0LA_0RE---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7388_09 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LF_0RE0RD_1LB0RA_0LE---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RF_0LE0LD_1RB0LA_0RE---_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7388_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1RD_1RE0LE_1LF0RC_1LB0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1LD_1LE0RE_1RF0LC_1RB0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7388_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1RD_1RE1LE_1LF0RC_1LB0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1LD_1LE1RE_1RF0LC_1RB0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7388_12 : ~halts (TM_from_str "1RB1LC_0LA0RB_0RD0RB_1LE1RC_0LF0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LB_0LD0LB_1RE1LC_0RF0RG_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7388_13 : ~halts (TM_from_str "1RB1LC_0LA0RC_0LD1RF_1RE1LB_1RC---_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7388_14 : ~halts (TM_from_str "1RB1LC_0LA0RC_0LD1RF_1RE1LB_1RC0LD_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
