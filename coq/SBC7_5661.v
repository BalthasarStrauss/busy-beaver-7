(* SBC7_5661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5661_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RG0LE_1LC---_1RG1RE_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RG0RE_0LB---_1RG0LG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RG1RE_0LF---_1RG0LG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_0RE---_0RB0LA_1RE0LG_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_5661_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_1RE---_0RB1LC_1RG0LE_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5661_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RB0RE_0LC1LG_1RE1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RB1LE_---0RA_1RD0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RB1LE_---0RA_1RD0LG_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5661_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RB1LE_---0RA_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5661_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RE0LA_0RB---_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RG0RE_0LC---_1RG1LC_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5661_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RB0RA_0RE1LC_1LF1RG_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5661_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RD1LC_0LF0LE_1LD1RB_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5661_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LA1RC_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5661_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0LC_1RE0LB_0RG0RB_0LA0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0RC_1LE0RB_0LG0LB_0RA0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
