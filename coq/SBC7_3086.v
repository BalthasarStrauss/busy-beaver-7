(* SBC7_3086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3086_00 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1RD_0LA1RA_1RC1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3086_01 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1RD_0LA1RC_1RC1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3086_02 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1RD_0LA1RD_1RC1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3086_03 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1RD_1LA0RE_1RF1LG_1RD0RF_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3086_04 : ~halts (TM_from_str "1RB0LE_0LC---_0RG0RD_1LE0RG_1RF1LE_1RG1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3086_05 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1LD_0LE0LC_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3086_06 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1LD_1RA1RE_1RG1LF_0LE0RC_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3086_07 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1RD_0LD1RE_0RF0LB_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3086_08 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3086_09 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3086_10 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0LD_0LE0RE_1RF1LG_1RC1RB_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0RD_0RE0LE_1LF1RG_1LC1LB_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3086_11 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0LD_0LE0RE_1RF1LG_1RC1RB_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0RD_0RE0LE_1LF1RG_1LC1LB_0RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3086_12 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3086_13 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF0LA_0RG1LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF0RA_0LG1RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3086_14 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF1LD_0RE0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF1RD_0LE0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
