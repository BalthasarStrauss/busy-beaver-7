(* SBC7_5503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5503_00 : ~halts (TM_from_str "1RB0RD_0LC---_0RF1RD_0LE0RG_1RG0LC_1LD1RE_0RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5503_01 : ~halts (TM_from_str "1RB0RD_0LC---_0RG1LD_0LE0RF_1RF0LC_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5503_02 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RD_0LE1RG_1RF1LC_0RC0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RD0LD_0RE1LG_1LF1RC_0LC0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5503_03 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RD_0RE0LD_1LB1RF_1RG0LA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5503_04 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RD_0RE0LD_1LB1RF_1RG0LC_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5503_05 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RD_0RE0LD_1LB1RF_1RG0LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5503_06 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RD_0RE0LD_1LB1RF_1RG1LG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_5503_07 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_0RE0LA_1RG1RF_0LD0RF_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_5503_08 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_0RE0LA_1RG1RF_1RG0RF_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5503_09 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RE0LA_1RB0RF_1RA0RG_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_1LE0RA_1LB0LF_1LA0LG_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5503_10 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RE0LG_1LC0RF_0RD1RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_1LE0RG_1RC0LF_0LD1LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5503_11 : ~halts (TM_from_str "1RB0RD_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5503_12 : ~halts (TM_from_str "1RB0RD_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5503_13 : ~halts (TM_from_str "1RB0RD_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5503_14 : ~halts (TM_from_str "1RB0RD_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
