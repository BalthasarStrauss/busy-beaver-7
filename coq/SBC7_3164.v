(* SBC7_3164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3164_00 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_0RE1LE_1RF0LG_1LE1RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3164_01 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LG_0RF1LD_1LD1RA_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3164_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LG_0RF1LD_1LD1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3164_03 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LG_0RF1LD_1LD1RA_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_3164_04 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_0RE0LG_1RF0LG_1LE1RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_3164_05 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_0RE0LG_1RF1LD_1LD1RA_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_3164_06 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_0RE0LG_1RF1LD_1LD1RA_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_3164_07 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_0RE0LG_1RF1RC_1LD1RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3164_08 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RE_1LE0RA_1LF1RC_1LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LE_1RE0LA_1RF1LC_1RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=111001 d1a=111 *)
Lemma sbc7_3164_09 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RE_1RE0RA_1LF1RC_1LG1LF_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LE_1LE0LA_1RF1LC_1RG1RF_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3164_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_1RE1LF_0RF0LC_1LC0RG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3164_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_1RE1LF_0RF0LC_1LC0RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3164_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_1RE1LF_0RF0LC_1LC0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3164_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_1RE1LF_0RF0LC_1LC0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3164_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_1RE1LF_0RF0LC_1LC0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
