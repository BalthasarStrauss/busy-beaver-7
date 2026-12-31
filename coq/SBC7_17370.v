(* SBC7_17370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17370_00 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_0RF0RA_1LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_0LF0LA_1RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17370_01 : ~halts (TM_from_str "1RB0RE_0RC0RE_0LD0LG_1LE---_1RA0LF_1LC1LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LE_0RD0RG_1RE---_1LA0RF_1RC1RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_17370_02 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LD_1RA0LG_1LF0RD_1LC---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD1RD_1LA0RG_1RF0LD_1RC---_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17370_03 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LC1LD_0LA0LF_1RB---_1LG0LC_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RC1RD_0RA0RF_1LB---_1RG0RC_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17370_04 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LC1LD_0LA0LF_1RB---_1LG0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RC1RD_0RA0RF_1LB---_1RG0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17370_05 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0LB_1RA1LF_1RC0RG_1LC0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0RB_1LA1RF_1LC0LG_1RC0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17370_06 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RA0LG_1LG0RC_0LE0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF1RD_1LA0RG_1RG0LC_0RE0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17370_07 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_1LB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_1RB0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=1 *)
Lemma sbc7_17370_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0LE1LA_1LC1LE_0RG0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0RE1RA_1RC1RE_0LG0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [0] [1] [1;0;0;1] [1;0;1;0] [0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17370_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA1LD_0LE0LC_1LC1LG_0RG---_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA1RD_0RE0RC_1RC1RG_0LG---_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17370_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_0LC---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_0RC---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17370_11 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LE0LD_0LC1LG_1LA0LA_0RA0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1RE0RD_0RC1RG_1RA0RA_0LA0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17370_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA1LD_0LC0LG_---0RF_1LB1RF_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LA1RD_0RC0RG_---0LF_1RB1LF_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17370_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC---_1LA0LA_1LE0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC---_1RA0RA_1RE0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17370_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_1RB0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_1LB0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
