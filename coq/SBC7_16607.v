(* SBC7_16607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16607_00 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RG0LD_1RE0LA_0RF0LA_---1RC_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16607_01 : ~halts (TM_from_str "1RB1RA_1LC1RD_---0LD_1LE0RA_1LF1LG_1LA0LC_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LD_---0RD_1RE0LA_1RF1RG_1RA0RC_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16607_02 : ~halts (TM_from_str "1RB1RA_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16607_03 : ~halts (TM_from_str "1RB1RA_1LC1RD_0LD1RB_1RE0LG_0LE1RF_0RB---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16607_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LC0LD_1LA1LC_1RF1RG_0RB0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16607_05 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LE0RD_---1RC_1RG0LF_0RB0LA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16607_06 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LE1RD_---0LB_1RF0LG_0RB0RC_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_16607_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RD1RC_1LE1RB_0LF---_1RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16607_08 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LE1LC_0RA0RF_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16607_09 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LE1RD_0RA0RF_0RG0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16607_10 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LE1RD_0RA0RF_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16607_11 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LE1RD_0RA0RF_1RG0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16607_12 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16607_13 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1RD_1RB0RG_0RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16607_14 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_0LE1LC_1RC1LC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
