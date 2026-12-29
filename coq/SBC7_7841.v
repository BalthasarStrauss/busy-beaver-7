(* SBC7_7841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7841_00 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0RF_0LE0LE_1LG1LA_0RA0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7841_01 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA0LE_1LF1RD_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_0RA0RE_1RF1LD_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7841_02 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA0LE_1LF1RD_---0LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_0RA0RE_1RF1LD_---0RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7841_03 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA0LE_1LF1RD_---0LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_0RA0RE_1RF1LD_---0RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7841_04 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_1LA0LE_1LF1LC_---0LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_1RA0RE_1RF1RC_---0RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7841_05 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_1LA0LE_1LF1LC_---0LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_1RA0RE_1RF1RC_---0RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_7841_06 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD0RC_1LE1RA_0LG0LF_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1LD0LC_1RE1LA_0RG0RF_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_7841_07 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD0RC_1LE1RA_1RD0LF_1LG0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1LD0LC_1RE1LA_1LD0RF_1RG0RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_7841_08 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD0RG_1LE1RA_1RD0LF_1LD0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1LD0LG_1RE1LA_1LD0RF_1RD0RE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_7841_09 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD0RG_1LE1RA_1RD0LF_1LD0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1LD0LG_1RE1LA_1LD0RF_1RD0RE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7841_10 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LF_1RE1RA_1LA1RG_0LA1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7841_11 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LF_1RE1RA_1LC1RG_0LA1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7841_12 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LG_1RE1RA_0RF1RA_1LB---_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7841_13 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LG_1RE1RA_1RF1RA_0LG---_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7841_14 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LG_1RE1RA_1RF1RA_1LB---_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
