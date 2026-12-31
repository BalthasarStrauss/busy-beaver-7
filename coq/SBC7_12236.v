(* SBC7_12236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12236_00 : ~halts (TM_from_str "1RB1RG_0LC1LF_1LD0RC_0LE0RD_0RF1LB_0RA---_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12236_01 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RA0LD_0RE1LA_1LB---_0LD0RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12236_02 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RA0LD_0RE1LA_1LB---_0LG0RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12236_03 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RA1RD_0RE0LB_1LA1RE_1LE0LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12236_04 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RA1RD_0RE0RA_1LA1RE_1RE0LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12236_05 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RD0LD_1RE1LC_1RF---_1RA1LF_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12236_06 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RD1LB_0RE0LA_1RA1RF_0RG---_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12236_07 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RE1LD_0LB0LE_0RA---_0LC0RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_1LE1RD_0RB0RE_0LA---_0RC0LF_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12236_08 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RE1LD_0LB0RF_0RA---_0LC0RF_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_1LE1RD_0RB0LF_0LA---_0RC0LF_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12236_09 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RE1LD_0LB1LE_0RF0LA_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12236_10 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RE1LD_0LB1RB_0RA---_0LC0RF_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_1LE1RD_0RB1LB_0LA---_0RC0LF_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12236_11 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LF0RD_0RE---_1LC1RG_1RD1LA_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12236_12 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_0LF1RB_0RA---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_0RF1LB_0LA---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12236_13 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF0LE_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF0RE_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12236_14 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF0LE_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF0RE_0LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.
