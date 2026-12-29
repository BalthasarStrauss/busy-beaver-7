(* SBC7_7777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE1RF_1RE1RA_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LD_0RE1RF_1RC0LB_1RE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7777_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LF1LA_---1RE_1RB0RD_0LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RF1RA_---1LE_1LB0LD_0RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7777_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RB1LD_0LE0RG_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LB1RD_0RE0LG_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LC_0LA0RE_1RF1RF_1RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE1RF_0LB0RA_1RG---_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE1RF_1LF0RA_1RG---_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RF1LD_1RE---_1RF0RF_0RB0LG_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RF1RB_1RE0LE_1LF0RG_---0LG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RG1LD_1RE0LE_1LG0RF_0RB1LA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_7777_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LC_1LA1RF_1RD0RG_0RC0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7777_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LD_1LA1RF_1RD0RE_0RC0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7777_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LD_1LA1RF_1RD0RG_0RC0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7777_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LD_1LA1RF_1RD1RG_0RC0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7777_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LD_1RE0LA_0RF1LG_0LA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
