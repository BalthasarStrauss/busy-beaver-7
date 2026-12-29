(* SBC7_4343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4343_00 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0LG_0LE0RE_1RG1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0RG_0RE0LE_1LG1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_01 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_04 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1RF_0RF1LC_0LA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1LF_0LF1RC_0RA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1RF_0RF1LC_0LA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1LF_0LF1RC_0RA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1RF_1RB1LC_0LA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4343_09 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RD_0LE1RF_1RB1LC_0LA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4343_10 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1LA_0RE1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1RA_0LE1RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=010010 d1a=011 *)
Lemma sbc7_4343_11 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1LA_1RB0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1RA_1LB0LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4343_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1LA_1RB1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1RA_1LB1RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=0011 *)
Lemma sbc7_4343_13 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1LF_1RB0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1RF_1LB0LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4343_14 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_1LE0LD_0LA1LF_1RB1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_1RE0RD_0RA1RF_1LB1RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.
