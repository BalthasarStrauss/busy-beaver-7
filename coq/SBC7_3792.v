(* SBC7_3792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3792_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE0RD_1RC0RD_1LA0LE_1LG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE0LD_1LC0LD_1RA0RE_1RG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_3792_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1LA_0RE---_1RA0LG_1LG0RA_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LE---_1LA0RG_1RG0LA_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3792_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1RD_0RC0RA_0LA---_1LG0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE1LD_0LC0LA_0RA---_1RG0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_3792_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1LA_0RE---_1RA0LB_0RG0RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RF1RA_0LE---_1LA0RB_0LG0LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_3792_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1LA_0RE---_1RA0LB_1RG0RA_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RF1RA_0LE---_1LA0RB_1LG0LA_1RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3792_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1LD_1RE1LC_0RC0LB_0LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RF1RD_1LE1RC_0LC0RB_0RD1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3792_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LG0RD_1RE0LC_1LA0RA_1LD---_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RG0LD_1LE0RC_1RA0LA_1RD---_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_3792_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LG1LA_0RE---_1RA0LB_1RC0RA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RG1RA_0LE---_1LA0RB_1LC0LA_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3792_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LG1RD_1RE---_1LA0RF_1RB0RB_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3792_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE---_1LA0RC_0RB1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3792_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE---_1LA0RC_0RG1LF_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3792_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE---_1LA0RC_1LG0LE_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3792_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE---_1LA0RC_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3792_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE---_1LA0RC_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3792_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE0LG_1LA0RC_1RD1LF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
