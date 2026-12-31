(* SBC7_14797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14797_00 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA---_1RE1LE_1RF1RF_0RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14797_01 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA0LG_1RE0LE_1LF1RF_0RA0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14797_02 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14797_03 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LF1RE_0RF0RA_0LG0LF_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14797_04 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LF1RE_0RF0RA_0LG0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14797_05 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LF1RE_0RF0RA_0LG0LG_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14797_06 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB0LD_0RA1LE_0LF0LE_1LA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RB0RD_0LA1RE_0RF0RE_1RA1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [0] [1] [1;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14797_07 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1LE_1RA0LC_0RA0LF_1LG1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1RE_1LA0RC_0LA0RF_1RG1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14797_08 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1LE_1RA0LC_0RA0LF_1LG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1RE_1LA0RC_0LA0RF_1RG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14797_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1LE_1RA0LC_0RF0LG_---1LD_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1RE_1LA0RC_0LF0RG_---1RD_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D F [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14797_10 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1LE_1RA0LC_1RA0LF_1LG1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1RE_1LA0RC_1LA0RF_1RG1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14797_11 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1LE_1RA0LC_1RA0LF_1LG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1RE_1LA0RC_1LA0RF_1RG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14797_12 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_0RE1RG_1LF0LE_0LB1LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14797_13 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD---_1RA1RE_0RF0RA_1LG0LF_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14797_14 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD0RG_1RA1RE_0RF0RA_1LC0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
