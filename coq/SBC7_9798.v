(* SBC7_9798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9798_00 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0RB_1RE1RA_1RF0LA_0LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9798_01 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0RB_1RE1RA_1RF0LA_0LE0RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9798_02 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0RB_1RE1RA_1RF1RG_0LE0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9798_03 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0RG_1LE1RA_0RA---_0LG0LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9798_04 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD1RB_1LE1RA_0RA---_0LG0LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9798_05 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD1RB_1LE1RA_1LC---_0LG0LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_9798_06 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD1RC_1LE1RB_1LA---_0LG0LB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_0LD1LC_1RE1LB_1RA---_0RG0RB_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9798_07 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD1RC_1LE1RB_1LA---_0LG0RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_0LD1LC_1RE1LB_1RA---_0RG0LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9798_08 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9798_09 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RG_1RD0RE_1LF1RA_0LB1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9798_10 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RG_1RD0RE_1LF1RA_0LB1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9798_11 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD1RB_0LE0RF_1RB1LC_0RD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0LD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9798_12 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1LE0RG_0RB1LF_0LD0LB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1RE0LG_0LB1RF_0RD0RB_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9798_13 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1LE0RG_0RB1LF_0LD0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1RE0LG_0LB1RF_0RD0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9798_14 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1LE0RG_0RB1LF_0LD1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1RE0LG_0LB1RF_0RD1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
