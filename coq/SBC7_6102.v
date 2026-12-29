(* SBC7_6102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6102_00 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RD1RE_0LC1RF_0RG0LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6102_01 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RD1RE_1LA1RF_0RG0LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6102_02 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LA_1RA0RG_1RG1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6102_03 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LA_1RE1RA_1RG0RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6102_04 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE1RG_1RF0LB_1RB1RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6102_05 : ~halts (TM_from_str "1RB0RF_0LC---_0LE0LD_1LC1RE_1RF0LF_0RD1LG_0RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6102_06 : ~halts (TM_from_str "1RB0RF_0LC---_0LE0LD_1LC1RE_1RF0LG_0RD1LG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6102_07 : ~halts (TM_from_str "1RB0RF_0LC---_0LF0LD_0RE0LB_1LB1LF_1RG1LE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RF0RD_0LE0RB_1RB1RF_1LG1RE_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6102_08 : ~halts (TM_from_str "1RB0RF_0LC---_0LF0LD_0RE0LB_1LB1RG_1RG1LE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RF0RD_0LE0RB_1RB1LG_1LG1RE_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6102_09 : ~halts (TM_from_str "1RB0RF_0LC---_0RA0LD_1LE1LC_1LF1LC_1RG0LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LA0RD_1RE1RC_1RF1RC_1LG0RA_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6102_10 : ~halts (TM_from_str "1RB0RF_0LC---_0RA0LD_1LE1LF_1LF1LC_1RG0LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LA0RD_1RE1RF_1RF1RC_1LG0RA_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6102_11 : ~halts (TM_from_str "1RB0RF_0LC---_0RA0LD_1LE1RE_1LF1LC_1RG0LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LA0RD_1RE1LE_1RF1RC_1LG0RA_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6102_12 : ~halts (TM_from_str "1RB0RF_0LC---_0RD0LB_1LE1LF_1LF1LC_1RG0LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LD0RB_1RE1RF_1RF1RC_1LG0RA_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6102_13 : ~halts (TM_from_str "1RB0RF_0LC---_0RD0RB_1LE0RG_1RA0RG_1LD1RC_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_6102_14 : ~halts (TM_from_str "1RB0RF_0LC---_0RD1LD_1LE0LB_1RA1LC_1RG1RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.
