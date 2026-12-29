(* SBC7_3607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_3607_00 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_1LG0LA_1LB1LC_0RE0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_1RG0RA_1RB1RC_0LE0LC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_3607_01 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_1RG0LA_1LB1LC_0RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_1LG0RA_1RB1RC_0LE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_02 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA0LG_---0RF_0RA1RD_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_03 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LG_---0RF_0RA1RD_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_04 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LG_1RC0RF_0RA1RD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100011 d1=101111 d1a=1011 *)
Lemma sbc7_3607_05 : ~halts (TM_from_str "1RB0LE_1LC1LE_---1LD_1LA0LB_0LD1LF_0RG0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---1RD_1RA0RB_0RD1RF_0LG0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1;0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_06 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LA0LD_1RA0LG_---0RF_0RA1RD_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_07 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LA0LD_1RA0LG_---0RF_0RA1RD_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_08 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD0LD_1RA0LG_---0RF_0RA1RD_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_09 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD0LD_1RA0LG_---0RF_0RA1RD_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_10 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD0LD_1RA0LG_---0RF_0RA1RD_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_11 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RD0LD_1RA0LG_---0RF_0RA1RD_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_12 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RG0LD_1RA0LA_0LD0RF_---1RC_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_13 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RG0LD_1RA0LA_1RC0RF_0RA1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3607_14 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RG0LD_1RA0LG_---0RF_0RA1RD_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
