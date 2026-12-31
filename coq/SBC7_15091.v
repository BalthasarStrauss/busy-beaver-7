(* SBC7_15091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15091_00 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1RB0RE_1RA---_0LA0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1LB0LE_1LA---_0RA0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15091_01 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1RC0RE_1RA---_0LA0RC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1LC0LE_1LA---_0RA0LC_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15091_02 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1RD0RE_1RA---_0LA0RD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1LD0LE_1LA---_0RA0LD_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15091_03 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1RD0RE_1RA---_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1LD0LE_1LA---_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15091_04 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1RD0RE_1RA---_0LA0RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1LD0LE_1LA---_0RA0LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15091_05 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD0RA_1RE0LF_0LD1RA_1LD1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15091_06 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD0RA_1RE0LF_0LF1RA_1LD1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15091_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD0RA_1RE0LF_1LD1RA_1LD1RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15091_08 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15091_09 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1LE0LE_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15091_10 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD1LF_0LE1RA_1LC0RD_1RE0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15091_11 : ~halts (TM_from_str "1RB0RG_0LC---_0LA1LD_1LE1LC_1LF1RA_0RE0LD_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RA1RD_1RE1RC_1RF1LA_0LE0RD_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15091_12 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1RE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15091_13 : ~halts (TM_from_str "1RB0RG_0LC---_0LE0LD_1LC1RE_1RF0LG_0RD1LG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15091_14 : ~halts (TM_from_str "1RB0RG_0LC---_0LE0RD_0RE0LB_1RF1LG_0RG1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RE0LD_0LE0RB_1LF1RG_0LG1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
