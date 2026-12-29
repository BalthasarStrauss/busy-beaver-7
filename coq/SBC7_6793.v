(* SBC7_6793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6793_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LA0LA_0RF0RA_1RB1RA_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6793_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LA0LA_0RF0RA_1RB1RF_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6793_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LA0LA_0RF1LA_1RB1RA_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6793_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LA0LA_0RF1LA_1RB1RF_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_6793_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LA1LG_0RF0RA_1RB1RF_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_6793_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LA1LG_0RF1LA_1RB1RF_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6793_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1RA0LF_0LE1RD_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_---0RD_1LA0RF_0RE1LD_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6793_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1RA0LF_1RA1RD_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_---0RD_1LA0RF_1LA1LD_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6793_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1RA0LF_1RA1RE_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_---0RD_1LA0RF_1LA1LE_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6793_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_---1LD_0LE0LA_1RF0LA_0RA0RF_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6793_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_---1LD_0LE1LG_1RF0LA_0RA0RF_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6793_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_---1RD_1LF1LE_0RA0LD_1RF1RG_1RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6793_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LA1LD_0LE0LC_1RA1RF_1LD---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6793_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LA1LD_0LE0LC_1RA1RF_1LD---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6793_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LB1LD_0LE0LC_1RA1RF_1LD---_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
