(* SBC7_4344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4344_00 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1RB_1RB0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1LB_1LB0LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_4344_01 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1RB_1RB1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1LB_1LB1RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4344_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1RD_1RB0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1LD_1LB0LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_4344_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1RD_1RB1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1LD_1LB1RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_04 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_0LF1LC_0RA1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_0RF1RC_0LA1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_0LF1LC_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_0RF1RC_1LG1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_0RF1LC_0LA---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_0LF1RC_0RA---_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_0RF1LC_0LA0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_0LF1RC_0RA0RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_0RF1LC_1LE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_0LF1RC_1RE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_09 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1LA1LF_0LB---_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1RA1RF_0RB---_1LG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_10 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1LA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1RA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_11 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_13 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4344_14 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
