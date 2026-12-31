(* SBC7_8639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_8639_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LF_1LF0LB_0LA1LF_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RF_1RF0RB_0RA1RF_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_8639_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LF_1LF1LB_0LA0LD_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RF_1RF1RB_0RA0RD_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_8639_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LF_1LF1LB_0LA1LF_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RF_1RF1RB_0RA1RF_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8639_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RA_0LF0LD_1LG0LF_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8639_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RA_0LF0LF_1LG0LF_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8639_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RA_0LF1RE_1LG0LF_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8639_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LC_1LF0LB_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RC_1RF0RB_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8639_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LC_1LF0LB_0LA0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RC_1RF0RB_0RA0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8639_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LC_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RC_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8639_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LD_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RD_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8639_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LE_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RE_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_8639_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LD1RA_0LG0LF_1RE1RF_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8639_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0RE0LG_1LF1LB_0LA0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RC_0LE0RG_1RF1RB_0RA0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8639_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LD_0RE0LG_1LF0LB_0LA0LF_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RD_0LE0RG_1RF0RB_0RA0RF_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8639_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LE_0RE0LG_1LF0RF_0LC0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RE_0LE0RG_1RF0LF_0RC0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
