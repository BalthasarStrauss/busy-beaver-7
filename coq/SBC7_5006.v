(* SBC7_5006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5006_00 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0RA_1RA1RG_1RF0LG_0RC---_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5006_01 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0RA_1RA1RG_1RF1RC_0RC---_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5006_02 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0RA_1RA1RG_1RF1RF_0RC---_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5006_03 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5006_04 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5006_05 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5006_06 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5006_07 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5006_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RB1LD_1LB1LF_0LA1RE_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1LB1RD_1RB1RF_0RA1LE_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5006_09 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RC0LD_1RE0LA_0RF1LG_0LA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5006_10 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RE1LD_1RB0LG_0RB0RF_1RA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5006_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RE1LD_1RB0LG_0RB0RF_1RA1LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5006_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RF1LD_1RE---_0RA0LF_1LC0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1LF1RD_1LE---_0LA0RF_1RC0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_5006_13 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RG0LD_1RE1LD_1RF0LG_---1RA_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5006_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_---0LD_1LE0RA_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_---0RD_1RE0LA_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
