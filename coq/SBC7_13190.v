(* SBC7_13190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13190_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LC_0LE0LB_0LF0RA_1LA1RA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RC_0RE0RB_0RF0LA_1RA1LA_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13190_01 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_1RC0RB_0LG1LF_0LB0RB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_1LC0LB_0RG1RF_0RB0LB_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13190_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1RD_0RB1LE_1LF0LG_0RG0LD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RD1LD_0LB1RE_1RF0RG_0LG0RD_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13190_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RF_0RA1LC_0LC0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LF_0LA1RC_0RC0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13190_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_0RE0RC_1LF0LA_1LB0LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_0LE0LC_1RF0RA_1RB0RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13190_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE1RG_1LB1LC_0LA0RD_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE1LG_1RB1RC_0RA0LD_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13190_06 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1RB_1LB1LC_0LA1RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE1LB_1RB1RC_0RA1LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13190_07 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RA_1LE0LG_1RD0LF_1LD0RE_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LA_1RE0RG_1LD0RF_1RD0LE_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13190_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0LD_1RB1LE_0LF0LD_1LD1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RC0RD_1LB1RE_0RF0RD_1RD1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_13190_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RC_1LE0RE_0LG0LF_1LE0LA_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13190_10 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LB1LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RB1RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13190_11 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LB1LG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RB1RG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13190_12 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_1LE0LA_0RG0LF_1LB1LD_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_1RE0RA_0LG0RF_1RB1RD_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13190_13 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0RC1RB_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0LC1LB_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13190_14 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1LA_0RE0LF_1LF1RD_0LG0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
