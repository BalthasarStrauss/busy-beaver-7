(* SBC7_3750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3750_00 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LA0LG_0LD0LF_1LG1LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD---_1RA0RG_0RD0RF_1RG1RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3750_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LA0LG_0LD1LF_1LG1RA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD---_1RA0RG_0RD1RF_1RG1LA_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3750_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0LF_1LE0RG_0RC1LE_0LA---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_3750_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---1RG_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_3750_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LD0RA_1LA0LF_1LG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3750_05 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1LF_1LA0LG_0LD0LC_1LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD1RF_1RA0RG_0RD0RC_1RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_3750_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1RB_1LC0RG_1LB0LF_1LD1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3750_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1RG_1LA0RE_1RC0LF_1LA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_3750_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD---_1RD1LA_0LD1LD_1RA1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3750_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RD_---0RE_0LF0RA_1LG1LD_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LD_---0LE_0RF0LA_1RG1RD_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3750_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_---1LA_1LA1LE_1RA1RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3750_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1LA1RD_1RC0LC_0RG0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3750_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1LA1RD_1RC0LC_0RG0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3750_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1LA1RD_1RC0LC_0RG1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3750_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1LC_1RA1LA_1RB0LD_1RA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
