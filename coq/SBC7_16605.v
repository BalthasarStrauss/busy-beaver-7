(* SBC7_16605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16605_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RC0LD_1LE1LC_1RF1RE_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_16605_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE1LD_0LB1LG_0LF0RA_0LE0RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B A [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_16605_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_0LE1LE_1RD1LF_0LG0LD_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_0RE1RE_1LD1RF_0RG0RD_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16605_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LF1LD_1LE1LF_0LB0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RF1RD_1RE1RF_0RB0RD_1LA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16605_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1LE0LG_1LC---_0RA0LA_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16605_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RG1LD_1RE1RF_---0RD_0RB0LG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16605_06 : ~halts (TM_from_str "1RB1RA_1LC1LC_0RG0LD_1RE0LA_0RF0LA_---1RC_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16605_07 : ~halts (TM_from_str "1RB1RA_1LC1LC_1LE0RD_0RF0LC_1RF0LA_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16605_08 : ~halts (TM_from_str "1RB1RA_1LC1LC_1LE0RD_0RF0LC_1RF0LA_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16605_09 : ~halts (TM_from_str "1RB1RA_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16605_10 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RD0LB_0LG0RE_1RF1RC_0LA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16605_11 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RD0LB_0LG0RE_1RF1RC_0RG1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_16605_12 : ~halts (TM_from_str "1RB1RA_1LC1LD_1RF0LD_1LE0LG_1LC0LB_---0RA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RD_1LF0RD_1RE0RG_1RC0RB_---0LA_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_16605_13 : ~halts (TM_from_str "1RB1RA_1LC1LD_1RF0LD_1LE0LG_1LC0LE_---0RA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RD_1LF0RD_1RE0RG_1RC0RE_---0LA_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16605_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LD0LB_1LE---_0RF0LF_1LB0RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0RD0RB_1RE---_0LF0RF_1RB0LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
