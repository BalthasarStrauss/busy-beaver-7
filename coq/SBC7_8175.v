(* SBC7_8175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8175_00 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LF_1LE1RB_0RB---_0LG0RD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RF_1RE1LB_0LB---_0RG0LD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8175_01 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LG_1LE1RB_0LF---_0LA0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RG_1RE1LB_0RF---_0RA0LF_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8175_02 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RD_1LE1RB_0RB---_0LG0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LD_1RE1LB_0LB---_0RG0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8175_03 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RD_1LE1RB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LD_1RE1LB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8175_04 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RD_1LE1RB_0RB---_0LG1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LD_1RE1LB_0LB---_0RG1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=11011 *)
Lemma sbc7_8175_05 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RG_1LE1LA_0LB---_0LG1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LG_1RE1RA_0RB---_0RG1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8175_06 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1LC_1LE1RB_0RB---_0LG0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1RC_1RE1LB_0LB---_0RG0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8175_07 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1LC_1LE1RB_0RB---_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1RC_1RE1LB_0LB---_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8175_08 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1LC_1LE1RB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1RC_1RE1LB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8175_09 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1RA_1LE1RB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1LA_1RE1LB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8175_10 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1RB_1LE1LB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1LB_1RE1RB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8175_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1RB_1LE1RB_0RB---_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1LB_1RE1LB_0LB---_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8175_12 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1RB_1LE1RB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1LB_1RE1LB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8175_13 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LB0RD_1LE1RB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RB0LD_1RE1LB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8175_14 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LB0RD_1LE1RB_0RB---_0LG1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RB0LD_1RE1LB_0LB---_0RG1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.
