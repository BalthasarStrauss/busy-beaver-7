(* SBC7_10090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10090_00 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE---_1LB0RA_1RE0LG_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10090_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE---_1LB0RA_1RE1LG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10090_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE0LG_1LB0RA_1RE1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10090_03 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE0LG_1LB0RG_1RE1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10090_04 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE1LG_1LB0RA_1RE1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10090_05 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE1RG_1LB0RA_1RE1LB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10090_06 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LE_1LC1RB_---1LA_1LG0LD_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10090_07 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LE_1LC1RB_---1LA_1RG0LD_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10090_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LA_0LD---_1LA0LG_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10090_09 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LA_0LD---_1LA1LG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10090_10 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LA_0LD---_1LA1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10090_11 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LA_0LD---_1RF1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_10090_12 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LA_1LD---_0RD1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10090_13 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LG_1LA1RC_0LE0LE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10090_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1RE0LG_1LA1RC_0LE0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
