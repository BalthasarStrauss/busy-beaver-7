(* SBC7_5894.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5894) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5894_00 : ~halts (TM_from_str "1RB0RE_1LC---_0LC0RD_1RA0LE_1LF1RC_1LD1RG_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RC0LD_1LA0RE_1RF1LC_1RD1LG_1RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5894_01 : ~halts (TM_from_str "1RB0RE_1LC---_0LC0RD_1RA0LE_1LF1RC_1LG0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RC0LD_1LA0RE_1RF1LC_1RG0RF_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5894_02 : ~halts (TM_from_str "1RB0RE_1LC---_0LC0RD_1RA0LE_1LF1RG_1LD0LF_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RC0LD_1LA0RE_1RF1LG_1RD0RF_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5894_03 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LC_1RE1RF_0RF1LD_0LC1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5894_04 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA1LF_0RE0RC_1LG0RE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA1RF_0LE0LC_1RG0LE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5894_05 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA1LF_0RE1RA_1LG0LE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA1RF_0LE1LA_1RG0RE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5894_06 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA1LF_0RE1RA_1LG0RE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA1RF_0LE1LA_1RG0LE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5894_07 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA1LF_1RD0RC_1LG0RE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA1RF_1LD0LC_1RG0LE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5894_08 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA1LF_1RD1RA_1LG0RE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA1RF_1LD1LA_1RG0LE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5894_09 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RE1LF_1LD1RA_1LG1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LE1RF_1RD1LA_1RG1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5894_10 : ~halts (TM_from_str "1RB0RE_1LC---_0LE0RD_1RA0LE_1LF1RG_1LD0LF_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RE0LD_1LA0RE_1RF1LG_1RD0RF_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5894_11 : ~halts (TM_from_str "1RB0RE_1LC---_0LE0RD_1RE0LE_1LF0RG_1RC0LA_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5894_12 : ~halts (TM_from_str "1RB0RE_1LC---_0LF0RD_1RA0LE_1LF1RC_1LD0RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RF0LD_1LA0RE_1RF1LC_1RD0LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5894_13 : ~halts (TM_from_str "1RB0RE_1LC---_0LF0RD_1RA0LE_1RC0RG_1LD1LF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RF0LD_1LA0RE_1LC0LG_1RD1RF_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_5894_14 : ~halts (TM_from_str "1RB0RE_1LC---_0LF0RD_1RA1LE_1LF1RG_1LD0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RF0LD_1LA1RE_1RF1LG_1RD0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
