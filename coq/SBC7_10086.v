(* SBC7_10086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10086_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1RE1LA_0LF---_1RG1LF_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10086_01 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD1RF_0RB1RE_0LA---_0LG0RG_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10086_02 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0LA_0LE0RA_1LF0LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_10086_03 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0LA_0LE0RG_1LF0RA_1RD1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10086_04 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0LA_1LE0RA_1RC1LG_1RD1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1LC1RE_0LF---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE0LC_0LF---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=11 d1a=1 *)
Lemma sbc7_10086_07 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE0LE_1LD1LA_0LG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_08 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE0LE_1LF---_1LA1LG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_09 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE0LE_1LF---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=11 d1a=1 *)
Lemma sbc7_10086_10 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE0LF_1LD---_0LG1LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_11 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE1LG_0LF---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_12 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE1LG_1LF---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10086_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RB_1RE1RE_0LF---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_10086_14 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RB_0LA0RE_---1LA_1LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LB_0RA0LE_---1RA_1RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.
