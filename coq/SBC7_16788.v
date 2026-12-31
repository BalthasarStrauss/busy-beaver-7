(* SBC7_16788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16788_00 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16788_01 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16788_02 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16788_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LC0LD_1LA1RB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16788_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LC0LD_1LA1RB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16788_05 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD0LC_1LE1LF_0RA0RG_0LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD0RC_1RE1RF_0LA0LG_0RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16788_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD0LC_1RE1LF_0RA0RE_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD0RC_1LE1RF_0LA0LE_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16788_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD0LD_0LE0LA_1RF1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16788_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LE0RD_1RG1LC_0RF0LA_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16788_09 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LF0RD_---0RE_1LC1RA_1LG0LE_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16788_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LF1LD_0RB---_0RG0LA_1RD1LC_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16788_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_0LE0LG_1LF0LG_0RA1RF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16788_12 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF0LB_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16788_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF1RD_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16788_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF1RG_0RA1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C E [1] [1] [0;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1;1] 15000%N. Qed.
