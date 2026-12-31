(* SBC7_10689.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10689) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10689_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0RE1LG_0LB0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10689_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1LC0LG_1RA0RA_0RE---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10689_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1LC1LG_0LB0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10689_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1LC1LG_0LD0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10689_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1LC1LG_1LB0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10689_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1LC1LG_1LD0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10689_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1RE1LG_1LB0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10689_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE1LD_0LB1LG_---0RA_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LE1RD_0RB1RG_---0LA_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10689_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_1LC0RB_0RB0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10689_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_1LC0RE_0RB0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_10689_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_---0LD_0LE1LD_0LF0LB_1RF1RB_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10689_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_---1LD_1RE0LF_1RA0RE_0LA0LG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10689_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_---1LD_1RE1LF_1RA0RE_1LA0LG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10689_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA0LD_1RE0LC_1RF---_1RA1LF_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10689_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA1LD_1LE---_1RF0LB_0LF0RB_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RA1RD_1RE---_1LF0RB_0RF0LB_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
