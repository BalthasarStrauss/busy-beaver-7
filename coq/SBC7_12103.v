(* SBC7_12103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12103_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE0LD_1LE0RB_0RF0RF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12103_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE0LD_1LE0RG_0RF0RF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12103_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_0LC1LD_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12103_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_0RD0LB_0LF0RA_1LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12103_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_0RD0LB_1LF0RA_0LD0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12103_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_0RD0LB_1LF0RA_1LC0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12103_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF0LD_1RE0LG_1RA0RB_0LC1LF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_12103_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF1LD_0LE0RA_0LC0RG_0RA---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF1RD_0RE0LA_0RC0LG_0LA---_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12103_08 : ~halts (TM_from_str "1RB1RF_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12103_09 : ~halts (TM_from_str "1RB1RF_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12103_10 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12103_11 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0RD_1RG1LE_0LF1LF_0RB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0LD_1LG1RE_0RF1RF_0LB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12103_12 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0RC1LC_1RA0LB_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12103_13 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0RD1LC_1RA0LB_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12103_14 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0RD1LC_1RA0LB_1RG---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
