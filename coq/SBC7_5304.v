(* SBC7_5304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA1LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC1RD_0RA0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC1LD_0LA0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1RG_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1LG_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_03 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1RG_0LC0LE_0RA1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1LG_0RC0RE_0LA1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=011 d1a=011 *)
Lemma sbc7_5304_04 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF1LD_1LE0LG_0LC0RE_1RA---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF1RD_1RE0RG_0RC0LE_1LA---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] [0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5304_05 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RD_0RF---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LD_0LF---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RD0LC_1LE1RG_0LF---_1RC0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RF1LD_0LE---_1RC0LC_1LA1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_08 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RF1LD_0LE---_1RC0LC_1LA1RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_09 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RF1LD_0LE---_1RC0LC_1LA1RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_10 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RF1LD_0LE---_1RC0LC_1LD1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_11 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RF1LD_0LE---_1RC0LC_1LD1RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5304_12 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RF1LD_0LE---_1RC0LC_1LD1RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5304_13 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LD0LB_1LE0RF_0RD---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_1RD0RB_1RE0LF_0LD---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5304_14 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LE0LD_1LC1RA_1RF0LG_---0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
