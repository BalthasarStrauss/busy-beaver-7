(* SBC7_15193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15193_00 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_1LC0RF_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_15193_01 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LD1LB_0RA0LC_0LF0LE_1RD1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_0RD1RB_0LA0RC_0RF0RE_1LD1LF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15193_02 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE0LD_0RC1LC_1RA1RF_1RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15193_03 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE0LD_0RD1LC_1RA1RF_1RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15193_04 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE0LD_1RA1LC_1RA1RF_1RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15193_05 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RB1RD_0RA0LE_1RC1LF_0LE1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15193_06 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_15193_07 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_1LE1LF_0RD0LA_1LB---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LA0RD_1RE1RF_0LD0RA_1RB---_1LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=1 *)
Lemma sbc7_15193_08 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA1LD_0LE---_1LF1LF_0LB0LF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LA1RD_0RE---_1RF1RF_0RB0RF_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15193_09 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RB1RD_1RE0LE_0RC1LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15193_10 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LC_1LB0RF_0RD1RD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15193_11 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA1LD_0LE1LD_1RF0LB_1RA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA1RD_0RE1RD_1LF0RB_1LA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15193_12 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA1RD_0LE1LD_1RF0LB_1RA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA1LD_0RE1RD_1LF0RB_1LA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15193_13 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD1LD_0LE0LC_1RF1LB_0RA0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD1RD_0RE0RC_1LF1RB_0LA0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15193_14 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD1LD_0LE0LC_1RF1LB_0RA0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD1RD_0RE0RC_1LF1RB_0LA0LB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.
