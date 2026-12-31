(* SBC7_11325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11325_00 : ~halts (TM_from_str "1RB1RD_1LC---_1LG1RA_0LE1RF_0LA1LE_0RC0RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11325_01 : ~halts (TM_from_str "1RB1RD_1LC---_1RA0RD_1RE0LE_1LF1RF_0RC0LG_1LC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11325_02 : ~halts (TM_from_str "1RB1RD_1LC---_1RA0RD_1RE0LE_1LF1RF_0RC0LG_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11325_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RA0RD_1RE1LE_1RF1RF_0RC0LG_1LC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11325_04 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LD_0RE0LD_0RF0LF_1LG1LC_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11325_05 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1RA_0LE1RF_0LA1LE_0RC0RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11325_06 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1RA_0LE1RF_0LA1LE_0RC0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11325_07 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0LD_0LE0RG_1LF1RA_1LB0LF_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LD0RD_0RE0LG_1RF1LA_1RB0RF_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11325_08 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE0RC_1LF1LD_1RD0LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE0LC_1RF1RD_1LD0RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11325_09 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE0RC_1LF1LD_1RD0LG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE0LC_1RF1RD_1LD0RG_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11325_10 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0LD_0LC1LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11325_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11325_12 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LD_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_11325_13 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_0RC0LA_1LF0LE_0LG1LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_0LC0RA_1RF0RE_0RG1RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_11325_14 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_0RC0LA_1LF0LE_1LG1LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_0LC0RA_1RF0RE_1RG1RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.
