(* SBC7_6216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6216_00 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6216_01 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6216_02 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6216_03 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6216_04 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6216_05 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE1LG_1RF1LC_0RA0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6216_06 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LG_0LE---_1RF1LC_1RA1RG_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6216_07 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LG_0LE---_1RF1LC_1RA1RG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6216_08 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LG_0LE---_1RF1LC_1RA1RG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6216_09 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LG_0LE---_1RF1LC_1RA1RG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_6216_10 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LB0LD_1LE0LG_1RF0LC_0RA0RF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_6216_11 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LB0LD_1LE0LG_1RF0LC_0RA0RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6216_12 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LE_1RD0LC_1RF1LD_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6216_13 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LE_1RD0LC_1RF1LD_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6216_14 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
