(* SBC7_15649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15649_00 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RD0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15649_01 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RE1RD_1LA0RE_0RB0LD_0LF0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15649_02 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RE1RD_1LA0RE_0RB0LD_0LG---_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15649_03 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RE1RD_1LA0RE_0RB0LD_1LF0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15649_04 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RE1RD_1LA0RE_0RB0LD_1LG---_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15649_05 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RF0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_15649_06 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LD0LD_1RE0LF_1RB1RG_1LA0RD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15649_07 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LE0RD_1LA0RE_0LD1RG_0RC---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LF_1RE0LD_1RA0LE_0RD1LG_0LC---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15649_08 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LG0LD_0LE0LG_1RF0LF_0RA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15649_09 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RD0RA_0RB1LE_---0LF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15649_10 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RE1RD_0RF1LA_---0LD_1RG0RE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15649_11 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RE1RD_0RF1LA_---0LD_1RG0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15649_12 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RF1LD_1LE0LG_0LB0LD_0LF0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LF_1LF1RD_1RE0RG_0RB0RD_0RF0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15649_13 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RF1LD_1LE1LG_0LB0LD_0LF0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LF_1LF1RD_1RE1RG_0RB0RD_0RF0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_15649_14 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LC1LD_0LE0LA_1LF0RA_1RE---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0RC1RD_0RE0RA_1RF0LA_1LE---_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A D [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
