(* SBC7_17337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17337_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_1LE1RD_1LB1LF_0LC0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LA_1RE1LD_1RB1RF_0RC0RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17337_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_1LE1RD_1LB1LF_0LC0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LA_1RE1LD_1RB1RF_0RC0RE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17337_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RE_0LA1RC_1RF0LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17337_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RE_0LE1RC_1RF0LB_0LA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17337_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RA_1LE---_1LB0RF_0RA1LE_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17337_05 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD---_1RF0LE_1LG1LD_1RA0RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17337_06 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD---_1RF0LE_1LG1LD_1RA1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17337_07 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD0LA_0LB0RE_1RF0LD_1LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RG_0RD0RA_0RB0LE_1LF0RD_1RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17337_08 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD0RF_1RF1LE_0LG0LF_0RA---_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17337_09 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD0RF_1RF1LE_0LG0LF_0RA---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17337_10 : ~halts (TM_from_str "1RB1RG_1RC0LG_0RD1LF_1LE1RA_0LF0RB_0LA0RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17337_11 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD---_0LF0RE_0RA0LC_1RE1RC_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17337_12 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD---_0LF0RE_0RA0LC_1RE1RC_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17337_13 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD---_1RA0LE_1RD1LF_0LB0RA_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17337_14 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD0LA_0LG1RE_0RC0LF_0LB0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RG_1RD0RA_0RG1LE_0LC0RF_0RB0LE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
