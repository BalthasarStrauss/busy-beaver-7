(* SBC7_10355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10355_00 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA1RD_0RB0LE_0LA1RF_0RB---_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA1LD_0LB0RE_0RA1LF_0LB---_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10355_01 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA1RD_0RB0LE_0LA1RF_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA1LD_0LB0RE_0RA1LF_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_02 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA1RD_0RB1LE_---1RF_0RB0LC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA1LD_0LB1RE_---1LF_0LB0RC_0RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_03 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0RA0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0LA0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10355_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE0LD_0RE---_1RF1LB_0RB0LA_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB0RA_0LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10355_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE0RD_0RA1LB_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE0LD_0LA1RB_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1LD_0RB0LC_1RD1LF_0LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE1RD_0LB0RC_1LD1RF_0RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1RD_0RB0LC_0RF1RF_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE1LD_0LB0RC_0LF1LF_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_08 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1RD_0RB0LC_1RB1RF_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE1LD_0LB0RC_1LB1LF_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_09 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1RD_0RB0LC_1RD1RF_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE1LD_0LB0RC_1LD1LF_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LF1RD_0LA0LE_---0LC_1RG1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RF1LD_0RA0RE_---0RC_1LG1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10355_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LF1RD_0LA0LE_0RB0LC_1RE1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RF1LD_0RA0RE_0LB0RC_1LE1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10355_12 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0RD_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0LD_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10355_13 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0RD_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0LD_1LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10355_14 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
