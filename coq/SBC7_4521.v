(* SBC7_4521.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4521) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4521_00 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4521_01 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RE_0LG0LE_0RA1LF_0RB---_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4521_02 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RE_1RD1RE_0RA1LF_0RB0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4521_03 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RF_1LE0LD_0LF0LA_1RB1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD0LF_1RE0RD_0RF0RA_1LB1RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4521_04 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RE_1LA1LD_0RF---_0RA1RB_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LE_1RA1RD_0LF---_0LA1LB_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_4521_05 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD0RA_1RE1LD_0LD0RF_---1RC_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4521_06 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD1RF_1LE0LD_0LA0RF_0RA1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_4521_07 : ~halts (TM_from_str "1RB0LG_1RC0LD_0LB---_1RF1LE_0LB1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_4521_08 : ~halts (TM_from_str "1RB0LG_1RC0LD_0LB---_1RF1LE_0LB1LE_1RF1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4521_09 : ~halts (TM_from_str "1RB0LG_1RC0LD_0LB0RA_1RE1LC_0RF---_0RG0RE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_4521_10 : ~halts (TM_from_str "1RB0LG_1RC0LD_0LB1LC_1RE1LC_1RF1RG_1RE---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_4521_11 : ~halts (TM_from_str "1RB0LG_1RC0LD_0LB1LC_1RF1RE_0LC---_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4521_12 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD0LG_0RE0RF_1LF1RA_0LG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4521_13 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD0RG_1LE0RB_0LF---_1LG0LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_4521_14 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD0RG_1LE0RB_0LF---_1LG0LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
