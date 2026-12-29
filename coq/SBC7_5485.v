(* SBC7_5485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5485_00 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LA_1LE1RF_1LD---_0RA0LB_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5485_01 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LA_1LE1RF_1LD---_0RA0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5485_02 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LC_1RE1RF_0LF---_0RA1LG_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5485_03 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LC_1RE1RF_0LF---_0RA1RG_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_5485_04 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LF_0RE---_1RF1RA_0LB0RB_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5485_05 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD---_1LG1RE_0RA0RF_1RG0RE_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5485_06 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RB_1RE0LF_1LD---_0LG1LF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5485_07 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0RB_1LF0LE_1LD0LD_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5485_08 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0RB_1LF0LE_1LD0LE_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5485_09 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0RB_1RF0LE_1LD0LE_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_5485_10 : ~halts (TM_from_str "1RB0RC_1RC1RB_1RD0LE_1LC0RF_1LD0LC_1LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1LD0RE_1RC0LF_1RD0RC_1RA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5485_11 : ~halts (TM_from_str "1RB0RC_1RC1RC_0LD0LG_1RF0LE_0RA1LD_1RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5485_12 : ~halts (TM_from_str "1RB0RC_1RC1RC_0LD1LE_1RF0LE_1RG1LD_1RA1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5485_13 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD---_0LE0RG_1LF0RE_1RD0LE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5485_14 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD---_0LE0RG_1LF0RE_1RD0LE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
