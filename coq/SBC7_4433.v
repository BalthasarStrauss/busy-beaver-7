(* SBC7_4433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4433_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD0LD_1RE1LF_0RF0LB_0LA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD0RD_1LE1RF_0LF0RB_0RA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_4433_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE0RD_1LG1RC_1LF1LB_1LA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE0LD_1RG1LC_1RF1RB_1RA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4433_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF0LD_1RE---_1LF0RF_0RB0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4433_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF1LD_1RE---_1LA0RF_0RB0LE_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4433_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_0RE0RA_1RF0RA_0LC---_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RB_0LE0LA_1LF0LA_0RC---_1RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4433_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_1RE1LD_0LG1RF_0LC---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RB_1LE1RD_0RG1LF_0RC---_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4433_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0RC_1LE0RC_0LF0RA_1LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0LC_1RE0LC_0RF0LA_1RB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4433_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0RC_1LE0RC_0LF1RA_1LB1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0LC_1RE0LC_0RF1LA_1RB1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001110 d1a=- *)
Lemma sbc7_4433_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---0RE_0RA1RF_0RE0LC_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---0LE_0LA1LF_0LE0RC_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001110 d1a=- *)
Lemma sbc7_4433_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---0RE_0RA1RF_0RE0LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---0LE_0LA1LF_0LE0RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4433_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---1RE_0LF0RD_0RG0RA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---1LE_0RF0LD_0LG0LA_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4433_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---1RE_0LF0RD_1LA0RA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---1LE_0RF0LD_1RA0LA_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4433_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---1RE_0LF1RC_0RG0RA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---1LE_0RF1LC_0LG0LA_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4433_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---1RE_0LF1RC_1LA0RA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---1LE_0RF1LC_1RA0LA_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4433_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_0LE0RE_0RF1RB_1RB---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_0RE0LE_0LF1LB_1LB---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
