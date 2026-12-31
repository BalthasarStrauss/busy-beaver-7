(* SBC7_12955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12955_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LA_1LE1LA_0RD0LF_1LD1LE_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RA_1RE1RA_0LD0RF_1RD1RE_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12955_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_0LE1RF_0RF1LC_0LA1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LF_0RE1LF_0LF1RC_0RA1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12955_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE1LF_0LF0LC_1RG0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE1RF_0RF0RC_1LG0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12955_03 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1LC1RA_0RF1RD_0LD1RB_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12955_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_1LE0LG_0LB0LF_1LE1RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12955_05 : ~halts (TM_from_str "1RB---_0RC1LC_0LD1LF_1RE0LB_1RC1RF_0RE0RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C C [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12955_06 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0RE_1RE1RG_0RF1LG_1LD0LG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12955_07 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB1LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB1RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12955_08 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1RC1LB_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1LC1RB_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12955_09 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF1RE_1LB0LB_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF1LE_1RB0RB_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12955_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1LE_0LE0RD_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RD1RE_0RE0LD_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12955_11 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LG1LD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RG1RD_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12955_12 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LG1LD_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RG1RD_0LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12955_13 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LB0LF_1LB1RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RB0RF_1RB1LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12955_14 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1LA_0RE0LF_1LF0RF_0LG1RB_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1RA_0LE0RF_1RF0LF_0RG1LB_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
