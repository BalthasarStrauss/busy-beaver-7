(* SBC7_1114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1114_00 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_1RD1RE_0RA0RF_1LG0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1114_01 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_1RD1RE_0RA1LB_---0RG_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1114_02 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_1RD1RE_1LB0RG_---0RA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1114_03 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_1RE1RF_1RB---_0RA0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1114_04 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_1RE1RF_1RD---_0RA0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1114_05 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RD0LC_1LE0RB_0LF1LC_0RA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1114_06 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RD0LC_1LE0RB_1RB1LC_0RA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1114_07 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE1LD_1LC0RA_1LA0RB_0RA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1114_08 : ~halts (TM_from_str "1RB0LA_0LC1RG_0RG1LD_1LE0LF_0RF0LG_---0LC_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LG_0LG1RD_1RE0RF_0LF0RG_---0RC_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1114_09 : ~halts (TM_from_str "1RB0LA_0LC1RG_1RE1LD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1114_10 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0LD_1RE0LA_1LF0RC_1LC0LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0LD0RD_1LE0RA_1RF0LC_1RC0RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1114_11 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0RA_1LD1RE_0LF1LE_1RB0LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0LD0LA_1RD1LE_0RF1RE_1LB0RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1114_12 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0RG_1RE0LF_0LD1RG_1LD1LF_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1114_13 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RA_1RD1RE_1LF1LB_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LA_1LD1LE_1RF1RB_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1114_14 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RA_1RE0LF_0RC1RF_1LG1LB_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LA_1LE0RF_0LC1LF_1RG1RB_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
