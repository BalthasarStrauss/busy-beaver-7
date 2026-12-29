(* SBC7_1215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1215_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_1RF0RD_0LC---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1215_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_1RF0RD_0LC---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1215_02 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_1RF0RD_0LE---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1215_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_1RF0RD_0RG---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1215_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_1RF0RD_1RA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1215_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_1RF0RD_1RG---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1215_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE0LD_0LE0RC_1LF1RA_1LC1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE0RD_0RE0LC_1RF1LA_1RC1RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1215_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE1LD_1LB0RF_0RD0LA_0LC0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE1RD_1RB0LF_0LD0RA_0RC0LB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1215_08 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE1LD_1LB0RF_0RD0LA_0LC0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE1RD_1RB0LF_0LD0RA_0RC0LF_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1215_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE1LD_1LB0RF_0RD0LA_0LC1LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE1RD_1RB0LF_0LD0RA_0RC1RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1215_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF0LD_1LE0RC_1LC1LB_0RA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF0RD_1RE0LC_1RC1RB_0LA0LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1215_11 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF0LD_1LE0RC_1LC1LB_0RA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF0RD_1RE0LC_1RC1RB_0LA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1215_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF0LD_1LE0RG_1LC1LB_0RA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF0RD_1RE0LG_1RC1RB_0LA0LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1215_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF0LD_1LE0RG_1LC1LB_0RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF0RD_1RE0LG_1RC1RB_0LA0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1215_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF1LD_0LE0LA_1LF0RC_1LA1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF1RD_0RE0RA_1RF0LC_1RA1LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
