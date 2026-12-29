(* SBC7_945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_945_00 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RC_1RE1RF_0LD0RA_1LB1LG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_945_01 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RG_1RE0RC_1LE0LF_0LB0RA_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_945_02 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LF_0RE0RC_1LF1RA_1LA0LD_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_945_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_04 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RD_1LE1LA_0LF0RB_1RC1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LD_1RE1RA_0RF0LB_1LC1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_05 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RD_1LE1LA_0LF0RB_1RC1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LD_1RE1RA_0RF0LB_1LC1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_06 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RD_1LE1LA_0LF0RB_1RC1LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LD_1RE1RA_0RF0LB_1LC1RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_945_07 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RG_1RE0RC_1LE0RF_0LA1LB_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_---0LE_1RB1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_---0RE_1LB1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LA0LE_0RD1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RA0RE_0LD1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_945_10 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LA0LE_0RD1LF_0LB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RA0RE_0LD1RF_0RB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_945_11 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LA0LE_0RD1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RA0RE_0LD1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LA0LE_1RB1LF_0LB1LD_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RA0RE_1LB1RF_0RB1RD_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LB0LE_1LF1LD_1LA1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RB0RE_1RF1RD_1RA1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_945_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LB0LE_1LF1LD_1LA1LB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RB0RE_1RF1RD_1RA1RB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
