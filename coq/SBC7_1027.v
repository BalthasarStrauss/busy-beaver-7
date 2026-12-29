(* SBC7_1027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1027_00 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1RC_0LB0RB_1RF1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1LC_0RB0LB_1LF1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1027_01 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1RE1RG_1RF1LB_0LB0RC_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0LA_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0LC_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0LE_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0LE_1LF1RA_0LG0RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0LG_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0LG_1LF1RA_0LG0RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_08 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0RA_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0RB_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_10 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0RC_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_11 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0RE_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_12 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0RG_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_13 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE1LB_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1027_14 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE1LF_1LC1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
