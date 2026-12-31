(* SBC7_17195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17195_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LA1LC_1RA1RG_0LE1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17195_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LC_1LB0RE_1RA0LB_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0101 d1a=01 *)
Lemma sbc7_17195_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LC_1LB0RF_1RA0LB_0RB0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;1] [1;0;1;0] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17195_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17195_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0LG---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17195_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_1LF0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17195_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE1LD_0LB0RD_1RG0LA_0RA---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE1RD_0RB0LD_1LG0RA_0LA---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=110 d1=100 d1a=- *)
Lemma sbc7_17195_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE1LD_1LB0RA_1RA0LB_---1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [1;1] [1] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17195_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF0LD_1LA---_1RB1LF_0LG1LB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF0RD_1RA---_1LB1RF_0RG1RB_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17195_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1LE0RC_1RB0LG_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1RE0LC_1LB0RG_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17195_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD1LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17195_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD1LC_1RE0LB_0RA0RA_1RG0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17195_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE0LD_1LE---_1RF1LB_0RA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17195_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0LE0LD_0RB0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17195_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0LE1LG_0RB0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;0;0;1] [1] [0;1;1] 15000%N. Qed.
