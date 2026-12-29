(* SBC7_2286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB0LG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB0RG_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB0RB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB0LB_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB0RB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB0LB_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB0RB_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB0LB_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB0RB_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB0LB_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RG1LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LG1RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_08 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RG1RC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LG1LC_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2286_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_1LG0RB_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_1RG0LB_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_1LG0RB_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_1RG0LB_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2286_11 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LG_0RG1LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RG_0LG1RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2286_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---1LA_1RF1LB_0RB1LD_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---1RA_1LF1RB_0LB1RD_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2286_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_0LA0RB_0LF0RC_1RA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_0RA0LB_0RF0LC_1LA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2286_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_0LB1LE_0RG0LF_1LA---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_0RB1RE_0LG0RF_1RA---_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
