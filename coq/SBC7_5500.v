(* SBC7_5500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5500_00 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD0LG_1RE0LA_1LD0RF_1RE0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD0RG_1LE0RA_1RD0LF_1LE0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5500_01 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD0LG_1RE0LA_1LD0RF_1RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD0RG_1LE0RA_1RD0LF_1LE0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5500_02 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD0LG_1RE0LA_1LF0RE_1RF0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD0RG_1LE0RA_1RF0LE_1LF0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5500_03 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA0RB_0RE---_1RF0LF_0LG0RC_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5500_04 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA1RA_0RE---_1RF0LF_0LG0RC_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5500_05 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD1LD_0LA1RE_0RD1RF_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5500_06 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD1LD_0LA1RE_0RD1RF_0RA0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5500_07 : ~halts (TM_from_str "1RB0RD_0LB1RC_0LA---_0RE1LF_1LF1RG_0LG0RB_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5500_08 : ~halts (TM_from_str "1RB0RD_0LB1RC_0LD0RG_1RF1LE_0LC1RG_0RA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1LC_0RD0LG_1LF1RE_0RC1LG_0LA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5500_09 : ~halts (TM_from_str "1RB0RD_0LB1RC_1LD1RG_1RB1RE_0LC1LF_1RC0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5500_10 : ~halts (TM_from_str "1RB0RD_0LB1RC_1LD1RG_1RB1RE_0LC1LF_1RD0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5500_11 : ~halts (TM_from_str "1RB0RD_0LC---_0LA0LD_1RE1LG_1RF0RB_1LC0LA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RA0RD_1LE1RG_1LF0LB_1RC0RA_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5500_12 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1LE1LF_0RF0LG_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5500_13 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1LE1LF_0RF0RF_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1RE1RF_0LF0LF_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5500_14 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1LE1LF_0RF1LE_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1RE1RF_0LF1RE_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
