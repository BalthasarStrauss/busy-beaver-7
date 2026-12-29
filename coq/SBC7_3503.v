(* SBC7_3503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3503_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD1RD_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3503_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1RF_1LD0LB_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3503_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1RF_1LD0LB_0RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3503_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1RF_1LD0LF_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3503_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1RF_1LD0RC_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3503_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1RF_1LD1RD_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3503_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_1LA0RF_1LA1LE_1RA1RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3503_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LF_1LA0RB_1RB0LC_0RG1RE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3503_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RD_0LA---_1LA1LB_1LE0RG_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3503_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RD_0LA---_1LA1LB_1LF0RG_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3503_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_0LA1RF_1LD0RC_0RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3503_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0LA_1LE---_0RA1LF_1RG0LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD0RA_1RE---_0LA1RF_1LG0RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3503_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0LA_1LE---_0RB1LF_1RG0LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD0RA_1RE---_0LB1RF_1LG0RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3503_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RE_1RE0LE_0RF0LE_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_3503_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RE_0RE0RF_1LF0LC_0LA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
