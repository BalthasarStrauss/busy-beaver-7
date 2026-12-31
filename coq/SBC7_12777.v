(* SBC7_12777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12777_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RB_1LB1LF_0LD1RG_0LG0LA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LB_1RB1RF_0RD1LG_0RG0RA_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G D [0] [0] [1;0] [0] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12777_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_0LB1RB_1LD1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_0RB1LB_1RD1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12777_02 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1LA_0RE0LF_1LF1RB_0LG0RE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1RA_0LE0RF_1RF1LB_0RG0LE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_12777_03 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RD_1LE0RF_1RC0LB_1RG0LD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12777_04 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE1LF_1LB0LD_0LG0LE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LC_1RE1RF_1RB0RD_0RG0RE_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110101 d1=110110 d1a=- *)
Lemma sbc7_12777_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LB1RD_0RE1RB_1LF0LC_0LB1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RB1LD_0LE1LB_1RF0RC_0RB1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;1;0] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12777_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1LA_0LE1RG_1LB1LC_0LA0RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1RA_0RE1LG_1RB1RC_0RA0LF_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12777_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE1RE_0LF0RD_1RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12777_08 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1LG_0RE0LF_1LF1LA_0LC0RF_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1RG_0LE0RF_1RF1RA_0RC0LF_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12777_09 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LD1LE_1LB0LA_0LG1RD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0RD1RE_1RB0RA_0RG1LD_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12777_10 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LE0LB_1LB0RF_0LD0LA_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0RE0RB_1RB0LF_0RD0RA_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_12777_11 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE1LG_0LF0LC_1RG0RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12777_12 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE---_0RF0LB_0LA0RB_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12777_13 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE1RE_0LF0RD_1RA1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12777_14 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LG_0LE0LF_1RB1LF_1LB1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RG_0RE0RF_1LB1RF_1RB1LC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
