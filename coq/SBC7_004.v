(* SBC7_004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_01 : ~halts (TM_from_str "1RB---_0LC1RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_004_02 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_1RE0LF_1RB0RD_1RE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF1RD_1LE0RF_1LB0LD_1LE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_004_03 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_04 : ~halts (TM_from_str "1RB---_0RC---_1LD1RG_0LE0RA_1RG1LF_0LG1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD1LG_0RE0LA_1LG1RF_0RG1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_05 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RD_1RE1LG_0RF0LC_1LC1RE_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_004_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_0LE1RB_0RG1LF_1RF1LG_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_0RE1LB_0LG1RF_1LF1RG_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RD_1RB1LF_0LB1LG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LD_1LB1RF_0RB1RG_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_1RA1LF_0LB0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_1LA1RF_0RB0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_004_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RF_0RF1LC_0LA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LF_0LF1RC_0RA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_004_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1LB1LF_1LG0LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1RB1RF_1RG0RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_004_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_004_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RG_1RB1LF_0LB1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LG_1LB1RF_0RB1RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
