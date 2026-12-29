(* SBC7_2215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2215_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LA_1RA0RG_1LF---_1RG1LF_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2215_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LA_1RA1RG_0LF---_1RD1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2215_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LC_1LA0LA_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_2215_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LG_0LE0RB_0RF1LD_1RA0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2215_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_0LB1RD_1LF---_1RG0RC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2215_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_0RB1LF_0RA0RB_1LG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_2215_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_0RB1LF_0RA0RB_1LG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2215_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_0RB1LF_0RA0RB_1RG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2215_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LA0RG_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2215_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LB1LF_0RA0RB_1LG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2215_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LB1LF_0RA0RB_1RG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2215_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0RD0LE_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2215_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0RD0RA_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2215_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0RD0RG_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2215_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0RD1LD_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
