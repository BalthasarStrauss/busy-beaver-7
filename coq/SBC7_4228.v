(* SBC7_4228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4228_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1LG_1LE1RB_0LB0RA_0LC0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4228_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1LG_1LE1RB_0LB0RA_1RE0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=001 *)
Lemma sbc7_4228_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0LB_0LA0LC_1LD1RF_---0RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0RB_0RA0RC_1RD1LF_---0LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=001 *)
Lemma sbc7_4228_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0LB_0LA0LC_1LD1RF_---0RG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0RB_0RA0RC_1RD1LF_---0LG_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4228_04 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RA_0RB0RB_0LA1RG_1LA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4228_05 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4228_06 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4228_07 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RE_0LB1RC_1LF0RD_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LE_0RB1LC_1RF0LD_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4228_08 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RE_1LB1RC_1LF0RD_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LE_1RB1LC_1RF0LD_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4228_09 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RF_1LA0LD_---1RC_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LF_1RA0RD_---1LC_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_4228_10 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RG_1LA1LB_1RA0RD_1LD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LG_1RA1RB_1LA0LD_1RD1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_4228_11 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RG_1LA1LB_1RA0RD_1LD1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LG_1RA1RB_1LA0LD_1RD1RF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_4228_12 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RG_1LA1LB_1RA1RC_1LD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LG_1RA1RB_1LA1LC_1RD1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_4228_13 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RG_1LA1LB_1RA1RC_1LD1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LG_1RA1RB_1LA1LC_1RD1RF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4228_14 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LC_0LA0RF_1RG1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RC_0RA0LF_1LG1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
