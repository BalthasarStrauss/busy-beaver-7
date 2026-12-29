(* SBC7_4676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4676_00 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LF0RD_1RA1LE_0LF1LF_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RF0LD_1LA1RE_0RF1RF_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4676_01 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RF0RD_0RG1LE_0LB---_0LD0RF_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4676_02 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RF0RD_0RG1LE_0LB---_0LD0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4676_03 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RF0RD_0RG1LE_0LB---_0LD0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4676_04 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RF0RD_0RG1LE_0LB---_0LD0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4676_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_---0LD_1LE1RF_1RB0LG_0RA0LB_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_---0RD_1RE1LF_1LB0RG_0LA0RB_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4676_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_---0LD_1LE1RF_1RB0LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_---0RD_1RE1LF_1LB0RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4676_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_---0LD_1LE1RF_1RC0LG_0RA0LB_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_---0RD_1RE1LF_1LC0RG_0LA0RB_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4676_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF0LD_0LE1RG_1RD0RB_1RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_4676_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF0RB_1LE0RG_0LB---_1LG0RA_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_1RF0LB_1RE0LG_0RB---_1RG0LA_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4676_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RA0LD_0LE1RG_1RD0RF_1LB0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4676_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RA0LD_0LE1RG_1RD0RF_1LB0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_4676_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RA_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_4676_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RA_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_4676_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RA_0RG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.
