(* SBC7_997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_997_00 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RG_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_997_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1LG1LE_0LF0RG_0LD0RB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1RG1RE_0RF0LG_0RD0LB_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=011 *)
Lemma sbc7_997_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1RB0LE_0LF0RA_0LB0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1LB0RE_0RF0LA_0RB0LG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_997_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1RB0LE_0LF0RA_0LB1RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1LB0RE_0RF0LA_0RB1LF_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_997_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1RB0LE_0LF0RD_0LB0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1LB0RE_0RF0LD_0RB0LG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_997_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1RB0LE_0LF0RD_0LB1RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1LB0RE_0RF0LD_0RB1LF_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_997_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1RF0LE_0LF0RA_0LB0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1LF0RE_0RF0LA_0RB0LG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_997_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1RF0LE_0LF0RD_0LB0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1LF0RE_0RF0LD_0RB0LG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_997_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0LA1LE_1LC1LC_0LE0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0RA1RE_1RC1RC_0RE0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_997_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1RG0LE_0RF0LE_0LC1RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_997_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RB0LE_1LF1LB_0LA0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LB0RE_1RF1RB_0RA0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_997_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0RD0RE_1LF0LE_0RG0LG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_997_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RD_0LA0LE_1RA1LF_0LB0LD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LD_0RA0RE_1LA1RF_0RB0RD_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_997_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RD_1RF0LE_1LD0LC_1LB0RA_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_997_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF0LE_1RB0LC_1LB1LA_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
