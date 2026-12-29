(* SBC7_4604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_00 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE1RG_0RF1LC_0LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE1LG_0LF1RC_0RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_01 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE1RG_1RF1LC_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE1LG_1LF1RC_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_02 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE1RG_1RF1LC_0RC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE1LG_1LF1RC_0LC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_03 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_1LE0RF_0RB1RF_---0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_1RE0LF_0LB1LF_---0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_04 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_1LE1RF_0RB0RF_---0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_1RE1LF_0LB0LF_---0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4604_05 : ~halts (TM_from_str "1RB0RA_0RC0LA_1RD1RA_1LE0RG_0LA1LF_0LG---_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_06 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RE_1RE0LE_1RF0RG_1LB0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RE_1RE0LG_1RF---_1LB0LA_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_08 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RE_1RE0LG_1RF---_1LB0LA_1RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4604_09 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RE_1RE1LG_1RF---_1LB0LA_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4604_10 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LF_0LE1RG_1RB1LC_0RA---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RF_0RE1LG_1LB1RC_0LA---_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4604_11 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LF_0LE1RG_1RB1LC_1RG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RF_0RE1LG_1LB1RC_1LG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4604_12 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4604_13 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4604_14 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
