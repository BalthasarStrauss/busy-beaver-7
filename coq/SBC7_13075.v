(* SBC7_13075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13075_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE1RG_1RB0LF_0RC1LD_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13075_01 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE1RA_1LC0RF_0LD1RB_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13075_02 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE1RA_1LC1LF_0RC1RG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13075_03 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_0RE1RA_1LB1RB_1LC1RF_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13075_04 : ~halts (TM_from_str "1RB---_0RC1LB_0LD0RE_0RE0LF_1LF0RF_0LG1LA_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_0RD0LE_0LE0RF_1RF0LF_0RG1RA_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_13075_05 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RD0RG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LD0LG_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13075_06 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0LE_1LE1LF_0LF0RF_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13075_07 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB---_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13075_08 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB0LB_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB0RB_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13075_09 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB0RA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB0LA_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13075_10 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB1RD_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB1LD_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13075_11 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB1RD_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB1LD_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13075_12 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE0RF_1RB0LB_0RG0RF_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13075_13 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RF_0LE0RG_0LF0RD_1RA0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13075_14 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RF_0LE1LG_0LF0RD_1RA0LB_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
