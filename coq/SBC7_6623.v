(* SBC7_6623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6623_00 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6623_01 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0LF_0LE0LD_1RF1LC_0RA---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0RF_0RE0RD_1LF1RC_0LA---_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6623_02 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0LF_0LE1RG_1RB1LC_0RA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0RF_0RE1LG_1LB1RC_0LA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6623_03 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0LF_0LE1RG_1RB1LC_0RE0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0RF_0RE1LG_1LB1RC_0LE0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6623_04 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE---_1RF0LF_0RC1RD_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6623_05 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE---_1RF0LF_0RC1RD_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6623_06 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE1LB_1RF1LD_0RC---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6623_07 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE1LF_1RF1LD_0RC---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6623_08 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE1RA_1RF1LD_0RC---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6623_09 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RB_0LE0LD_1RF1LC_0RA---_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD1LB_0RE0RD_1LF1RC_0LA---_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6623_10 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_0RF0LB_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6623_11 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_0RF0LB_0LG0RB_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6623_12 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_0RF1LF_0LA0RB_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6623_13 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_0RF1LF_0LA0RB_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6623_14 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE1RA_1RB0RF_0LC---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
