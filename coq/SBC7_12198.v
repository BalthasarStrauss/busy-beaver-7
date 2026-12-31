(* SBC7_12198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12198_00 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0RE_1RF0RE_1LF0LE_0LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD0LE_1LF0LE_1RF0RE_0RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12198_01 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0RF_1LA0LE_1RF1LD_0RD1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_12198_02 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RG1RF_1LC0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12198_03 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RA_1LE0LE_0LF1LE_1RF1RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12198_04 : ~halts (TM_from_str "1RB1RG_0LC---_0LA1LD_1RE1LC_0LC1RF_1RA0LE_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12198_05 : ~halts (TM_from_str "1RB1RG_0LC---_0LA1LD_1RE1LC_1RA0RF_0LD0LD_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12198_06 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_1LE0LB_0RE1LF_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12198_07 : ~halts (TM_from_str "1RB1RG_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12198_08 : ~halts (TM_from_str "1RB1RG_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12198_09 : ~halts (TM_from_str "1RB1RG_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12198_10 : ~halts (TM_from_str "1RB1RG_0LC---_0LE0LD_1LC1LE_0LF0RA_1LG0LA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RE0RD_1RC1RE_0RF0LA_1RG0RA_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12198_11 : ~halts (TM_from_str "1RB1RG_0LC---_0LE0LD_1LC1LE_0LF0RA_1RG0LA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RE0RD_1RC1RE_0RF0LA_1LG0RA_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12198_12 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1RE0LC_0RB0RA_1LD1LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1LE0RC_0LB0LA_1RD1RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12198_13 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1RE0LC_1LF0RA_1LD1LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1LE0RC_1RF0LA_1RD1RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_12198_14 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1RE0LC_1LF0RA_1LD1LF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1LE0RC_1RF0LA_1RD1RF_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.
