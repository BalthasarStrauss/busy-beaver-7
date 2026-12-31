(* SBC7_17227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17227_00 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RB_1LB---_0RA0LF_0RG0LE_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17227_01 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1LC_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17227_02 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD0RA_1LD1RE_0RG1LA_---0LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_17227_03 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1LC_0LE0LC_1RF1LB_0RG1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1RC_0RE0RC_1LF1RB_0LG1LD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17227_04 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD1LA_0RE---_1LA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17227_05 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD---_1LE0RE_0RA1LE_1RD0LB_0LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17227_06 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD0LF_1LE0RF_0LA---_0LB0RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD0RF_1RE0LF_0RA---_0RB0LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_17227_07 : ~halts (TM_from_str "1RB1RF_1RC1RB_0RD0RA_1RE1LG_1LA---_1RG0LD_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17227_08 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RA_0LA0LE_1RA1LD_1RG---_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17227_09 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RE_1LA0LE_1LD0RF_0LB0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17227_10 : ~halts (TM_from_str "1RB1RF_1RC1RC_0LD---_0LF0LE_0RA1LD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17227_11 : ~halts (TM_from_str "1RB1RF_1RC1RC_0LD---_0LF0LE_0RA1RD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17227_12 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LD0LG_1RF1LE_1RA0LC_0RA---_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17227_13 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD---_0LE1LA_0LB1LE_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17227_14 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD---_0LE1LA_0LB1LE_0RA0RG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
