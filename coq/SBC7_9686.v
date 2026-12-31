(* SBC7_9686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9686_00 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1RC_1RE---_1LA1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9686_01 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RE1LD_1LE0LG_1RF0LA_1LE0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_0LE1RD_1RE0RG_1LF0RA_1RE0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9686_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LE1RD_0RC0LE_0LA0RA_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_1RE1LD_0LC0RE_0RA0LA_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9686_03 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9686_04 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9686_05 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LG1RD_0RE0LE_1LF1RA_0LA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9686_06 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9686_07 : ~halts (TM_from_str "1RB1LF_0LC0RC_0LA1RD_0RE0LC_1LC0RC_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_0RA1LD_0LE0RC_1RC0LC_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9686_08 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RD0RB_1RE1RG_1LA1LA_0LE0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9686_09 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RD1RC_1LE1RB_0LA---_0LG0RD_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_0LD1LC_1RE1LB_0RA---_0RG0LD_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_9686_10 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RD1RC_1LE1RB_1LA0LG_0LE0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_0LD1LC_1RE1LB_1RA0RG_0RE0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9686_11 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RE1RD_0RE---_1LF1RA_0LA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9686_12 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RE1RD_0RE---_1LF1RA_0LA0RG_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9686_13 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RE1RD_0RE0LG_1LF1RA_0LA0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_9686_14 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RG1LD_1LE0LC_1RA1RE_0RE1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
