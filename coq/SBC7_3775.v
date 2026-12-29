(* SBC7_3775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3775_00 : ~halts (TM_from_str "1RB0LF_0LC---_1RD0LD_0RE1LF_1LB1RC_0RG0RA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3775_01 : ~halts (TM_from_str "1RB0LF_0LC---_1RD0LD_0RE1LF_1LB1RC_1RA0RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3775_02 : ~halts (TM_from_str "1RB0LF_0LC---_1RD0LD_0RE1RB_1LF1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3775_03 : ~halts (TM_from_str "1RB0LF_0LC---_1RD0RD_1RE0LG_1LA0RG_1LD0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LD0LD_1LE0RG_1RA0LG_1RD0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3775_04 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC0LG_1RF0RE_0RA0RD_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3775_05 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC0LG_1RF0RE_0RA1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3775_06 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC0RE_1RF1LE_0RA1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3775_07 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC1LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3775_08 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1RA1LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3775_09 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0RD_1RE0LG_1RF1RD_1LD0RA_1LC1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3775_10 : ~halts (TM_from_str "1RB0LF_0LC---_1RF1LD_1LE0RG_0LC1RA_0RD0LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LF1RD_1RE0LG_0RC1LA_0LD0RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3775_11 : ~halts (TM_from_str "1RB0LF_0LC---_1RF1LD_1LE0RG_0LC1RA_0RD0LB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LF1RD_1RE0LG_0RC1LA_0LD0RB_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_3775_12 : ~halts (TM_from_str "1RB0LF_0LC---_1RF1RD_1LC1LE_1RA0LD_1RG0RF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3775_13 : ~halts (TM_from_str "1RB0LF_0LC0LA_---1LD_0RE---_1LF0RF_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RA_---1RD_0LE---_1RF0LF_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3775_14 : ~halts (TM_from_str "1RB0LF_0LC0LA_0RE1LD_0RE---_1LF0RF_0LG1RB_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RA_0LE1RD_0LE---_1RF0LF_0RG1LB_1LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
