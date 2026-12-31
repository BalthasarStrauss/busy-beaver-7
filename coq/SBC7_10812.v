(* SBC7_10812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_00 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RC1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LC1RF_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_01 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RC1LF_0LB0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LC1RF_0RB0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_02 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RC1LF_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LC1RF_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_03 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RC1LF_0LB1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LC1RF_0RB1LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_04 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RF1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LF1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_05 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RF1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LF1RF_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10812_06 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1RE_1RC1LF_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1LE_1LC1RF_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10812_07 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RF_1LE---_0RF0LC_1RG1LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LF_1RE---_0LF0RC_1LG1RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10812_08 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RF_1LE---_0RF0LC_1RG1LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LF_1RE---_0LF0RC_1LG1RF_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10812_09 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RG_1LE---_1RF0LC_0LF0RC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LG_1RE---_1LF0RC_0RF0LC_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10812_10 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RG_1LE---_1RF0LC_0LF0RC_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LG_1RE---_1LF0RC_0RF0LC_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10812_11 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RG_1LE---_1RF0LC_0LG0RC_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LG_1RE---_1LF0RC_0RG0LC_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10812_12 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB1LC_1LE---_1RF0LC_1LF0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB1RC_1RE---_1LF0RC_1RF0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_10812_13 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD---_0RE0RG_1LF1RA_0LB1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10812_14 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD0RA_1LE0RA_1LF0LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1LD0LA_1RE0LA_1RF0RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
