(* SBC7_5895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5895_00 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0LD_0RE1LA_0LF1RD_0RB0LC_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0RD_0LE1RA_0RF1LD_0LB0RC_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_01 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0RD_1RA0LE_1LF1RC_1LD0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0LD_1LA0RE_1RF1LC_1RD0RF_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_02 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0RD_1RA0LE_1LF1RC_1LD0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0LD_1LA0RE_1RF1LC_1RD0RF_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_03 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0RD_1RA0LE_1LF1RC_1LD0LF_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0LD_1LA0RE_1RF1LC_1RD0RF_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_04 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0RD_1RA0LE_1LF1RC_1LD0LF_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0LD_1LA0RE_1RF1LC_1RD0RF_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_05 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0RD_1RA0LE_1LF1RC_1LD0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0LD_1LA0RE_1RF1LC_1RD0RF_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_06 : ~halts (TM_from_str "1RB0RE_1LC---_0LG0RD_1RA0LE_1LF1RC_1LD0LG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RG0LD_1LA0RE_1RF1LC_1RD0RG_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5895_07 : ~halts (TM_from_str "1RB0RE_1LC---_0RA1LD_1RA0RC_1RD0LF_1LG1RF_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5895_08 : ~halts (TM_from_str "1RB0RE_1LC---_0RA1LD_1RA0RC_1RD0LF_1LG1RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5895_09 : ~halts (TM_from_str "1RB0RE_1LC---_0RA1LD_1RA0RC_1RD0LF_1LG1RF_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5895_10 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5895_11 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0RD_1RA0LE_1LF1RG_1LD0LF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD0LD_1LA0RE_1RF1LG_1RD0RF_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_5895_12 : ~halts (TM_from_str "1RB0RE_1LC---_0RF0LD_0LE1LD_1RC0LA_1RG1RB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF0RD_0RE1RD_1LC0RA_1LG1LB_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5895_13 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RA0LG_1LG0RC_0LB1LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF1RD_1LA0RG_1RG0LC_0RB1RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5895_14 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RA0LG_1LG0RC_1LE1LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF1RD_1LA0RG_1RG0LC_1RE1RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
