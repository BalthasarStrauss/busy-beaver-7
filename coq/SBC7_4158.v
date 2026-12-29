(* SBC7_4158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4158_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RD_1LE0RG_0LA0RB_0LC1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=0011 *)
Lemma sbc7_4158_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RD_1LE0RG_0LA0RB_1LE0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4158_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RD_1LE0RG_0LA0RB_1LE1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4158_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RF_1LC1LE_0RA---_1LG0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=010010 d1a=011 *)
Lemma sbc7_4158_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RF_1LE0RG_0LA0RB_1LE0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4158_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RF_1LE0RG_0LA0RB_1LE1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4158_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1LC1RE_0LA---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_4158_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1LE0RF_1LA---_0LC0LD_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4158_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE0LC_0LA---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4158_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE0LD_0LA---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4158_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE0LF_0LA---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4158_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE0LF_0LD---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4158_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE1LF_0LD---_1LA1RF_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4158_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE1RE_0LA---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4158_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LC0LD_1LA0RE_1LA0LG_1LD1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RC0RD_1RA0LE_1RA0RG_1RD1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
