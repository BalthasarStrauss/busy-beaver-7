(* SBC7_6182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_6182_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE1LE_1LF0LC_0RG0LD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE1RE_1RF0RC_0LG0RD_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6182_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RE_1LE---_1RG0LF_0RG1RB_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6182_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RB_0LE0RD_1LB0LF_1LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LB_0RE0LD_1RB0RF_1RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6182_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RB_0LE0RD_1RB0LF_1LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LB_0RE0LD_1LB0RF_1RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6182_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0RE_1RA0LC_1LA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6182_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0RE_1RA0LC_1LA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6182_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0RE_1RA0LC_1LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6182_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0RE_1RA0LC_1LA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6182_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0RE_1RA0LC_1LG0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6182_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0RE_1RA0LC_1LG1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6182_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RD_0LE---_1RF0LF_0RG1LB_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6182_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RD_0LE---_1RF0LF_0RG1LB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6182_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LB_0LE---_1RF0LF_0RG1LB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6182_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE---_0LF1LE_1RF0RG_0LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6182_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
