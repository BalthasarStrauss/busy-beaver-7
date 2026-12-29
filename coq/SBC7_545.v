(* SBC7_545.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 545) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_545_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1RE1RG_1LF0RD_1LC0LG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_545_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1RE1RG_1LF0RD_1RC0LE_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_545_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1RE1RG_1LF0RD_1RC0LG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_545_03 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LD_0RE0LG_1RF0RD_1RG0RC_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_545_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LF_1RE0LC_1RF1RD_1LD0RG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_545_05 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LG_1LE1RB_1LC0LF_0RD0RD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RG_1RE1LB_1RC0RF_0LD0LD_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_545_06 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LG_1LE1RB_1LC0LF_0RG0RD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RG_1RE1LB_1RC0RF_0LG0LD_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_545_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LG_1LE1RB_1LC0LF_1RG0RD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RG_1RE1LB_1RC0RF_1LG0LD_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_545_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RG_1LE1RD_1RD1LF_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LG_1RE1LD_1LD1RF_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=0101 *)
Lemma sbc7_545_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1LA_0LG0LE_1LD1LF_1LF0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RC1RA_0RG0RE_1RD1RF_1RF0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_545_10 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RA_0LE0LB_0RA0LF_1LG0LD_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LA_0RE0RB_0LA0RF_1RG0RD_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_545_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RA_0LE0LG_1LB0LF_1LG0RF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LA_0RE0RG_1RB0RF_1RG0LF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_545_12 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RD_0LE0RA_1RB1LF_0LG0RC_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LD_0RE0LA_1LB1RF_0RG0LC_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_545_13 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RD_0LE0RA_1RB1LF_0LG1RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LD_0RE0LA_1LB1RF_0RG1LF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_545_14 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RF_1RE0RB_0RA0LF_0LG1LG_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
