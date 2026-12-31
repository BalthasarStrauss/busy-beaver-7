(* SBC7_20014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20014_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_0LF1LE_1LG0LD_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20014_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_1LF1LE_1LG0LD_1RE0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20014_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_1LF0LG_---0LA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20014_03 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LE1LG_1RF0LD_---0RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_20014_04 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RB1LD_1LA0LE_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LB1RD_1RA0RE_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20014_05 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RB1LD_1LA1LE_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LB1RD_1RA1RE_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20014_06 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LF0RB_1RE0LB_0RB1RG_0RD1LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20014_07 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE0LD_1LE0LF_0RA1LG_1LC1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20014_08 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF0LD_0LE0LG_0RF---_1RA0RD_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20014_09 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG0LD_1LE0LF_0RA---_1LC0RB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20014_10 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG0LD_1LE0LF_0RA---_1LC0RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20014_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RA0LD_0LC1LE_1LF1LG_0LC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LD_1LA0RD_0RC1RE_1RF1RG_0RC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20014_12 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RA0LD_1LE0LF_0RA0LG_1LC1RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20014_13 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LD_0RE0LA_0LC1RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20014_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LD_0RE0LA_0LC1RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
