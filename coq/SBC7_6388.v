(* SBC7_6388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6388_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RE_0RF0LG_0RA0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6388_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RE_0RF0LG_0RA0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6388_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RE_0RF1LG_0RA0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6388_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1RE0LG_1RA0RB_0LC1LF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6388_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE0LF_1RF0LC_0RA1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6388_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG1LD_1RE1RB_1LA0LF_---0RG_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6388_06 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6388_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6388_08 : ~halts (TM_from_str "1RB0RF_1LC1RF_---1RD_1LA1LE_0RA0LD_1RG0LB_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6388_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_0LF1LA_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_1RE1RG_0RF1RA_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6388_10 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_1RB1LE_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_1RE1RG_1LB1RE_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_6388_11 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LE0LD_0RB1LG_1RD0LB_1LB0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_6388_12 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LE1LD_0RE0RG_1RA0LB_1RD---_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6388_13 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LG0LD_0LE0RC_1LA1LG_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RG0RD_0RE0LC_1RA1RG_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6388_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LG0LD_0LE1LD_1LA1LG_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RG0RD_0RE1RD_1RA1RG_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
