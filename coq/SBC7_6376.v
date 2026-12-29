(* SBC7_6376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6376_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1LA1LG_0RF1RC_1RB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1RA1RG_0LF1LC_1LB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6376_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1LA1LG_0RF1RC_1RB1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1RA1RG_0LF1LC_1LB1RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6376_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1LA1RF_0RA1LG_0LE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1RA1LF_0LA1RG_0RE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6376_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1LA1RF_0RA1LG_0LE1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1RA1LF_0LA1RG_0RE1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6376_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1LE0LG_1RF1RC_0RA1RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6376_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1LE0LG_1RF1RC_0RA1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6376_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---0RG_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6376_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---1RG_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6376_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---1RG_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6376_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---1RG_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6376_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1LB_1RE0LG_0RA---_0RD1RG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD1RB_1LE0RG_0LA---_0LD1LG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_6376_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1RC_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6376_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0LE1LC_1RF1LG_0RA---_0LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6376_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0LE1LC_1RF1LG_0RA---_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6376_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RB1LC_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
