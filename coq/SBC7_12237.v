(* SBC7_12237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12237_00 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF0RA_0RE---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF0LA_0LE---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12237_01 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF0RA_0RE---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF0LA_0LE---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12237_02 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF0RA_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF0LA_0LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12237_03 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF1LF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF1RF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12237_04 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF1RB_0RE---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF1LB_0LE---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12237_05 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF1RB_0RE---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF1LB_0LE---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12237_06 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF1RB_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF1LB_0LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12237_07 : ~halts (TM_from_str "1RB1RG_0LC1LG_1RG1LD_1LE0LF_0RD1LB_1LC---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1LG1RD_1RE0RF_0LD1RB_1RC---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_12237_08 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LD0RD_1RE0LF_0RF0RB_1LC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12237_09 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RE1LD_0LB0RG_0RF---_0RA0RE_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12237_10 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RE1LD_0LB1LE_0RF0LA_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12237_11 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RE1LD_0LB1LE_0RF0LA_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12237_12 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RE1LD_0LB1LF_0RF---_0RA0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12237_13 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RE1LD_0LB1LF_0RF---_0RA0RE_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12237_14 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RE1LD_0LB1LF_0RF---_0RA0RE_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
