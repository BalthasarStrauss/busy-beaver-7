(* SBC7_5584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5584_00 : ~halts (TM_from_str "1RB0RD_0RC1RC_0RD0LD_1LE0LG_0LF0RF_0LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5584_01 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD0RF_0LE0RA_1LG1RB_0LD---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5584_02 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD1RF_0LE0RA_1LG1RB_0LG---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_03 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_0LD1RE_0RF0RA_1LG0LF_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_04 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_0LD1RE_1RF0RA_0LG0LA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_05 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_0LD1RE_1RF0RA_0LG0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_06 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_0RE1RG_1LF0LE_0LB1LF_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_07 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_0RE1RG_1LF0LE_0LB1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_08 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1RE1RG_0LF0LF_0LB1LF_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_09 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1RE1RG_0LF0LF_0LB1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_10 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1RE1RG_0LF0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5584_11 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1RE1RG_1LE0LF_0LB1LF_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5584_12 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5584_13 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5584_14 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD1RF_0LE0RB_1RB0LB_1RG---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
