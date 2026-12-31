(* SBC7_17502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17502_00 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0LA_0RF0LE_0RC1LC_---1RE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD0RA_0LF0RE_0LC1RC_---1LE_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17502_01 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0LA_1RB1LE_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0RA_1LB1RE_0RA1RF_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17502_02 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1LB---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1RB---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17502_03 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17502_04 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE---_1RA1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE---_1LA1RF_1RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17502_05 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LD_0LE0RF_1RA0LB_0LB1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RD_0RE0LF_1LA0RB_0RB1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17502_06 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LE0RD_0RA1LB_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_0RE0LD_0LA1RB_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17502_07 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RD_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LD_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17502_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RG_0LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LG_0RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17502_09 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RG_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LG_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17502_10 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LG_1LF1RA_0RE---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RG_1RF1LA_0LE---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17502_11 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RD0RA_1LA0RE_0RC1RG_1LD0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1LD0LA_1RA0LE_0LC1LG_1RD0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17502_12 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LA_1LE1LB_0LB---_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RA_1RE1RB_0RB---_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17502_13 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RF_1LE0LD_1LB1LF_0RB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1LF_1RE0RD_1RB1RF_0LB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17502_14 : ~halts (TM_from_str "1RB0RC_0LA0LA_1RD0LF_1LE1RA_1LF0LE_1LB1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RA_1LD0RF_1RE1LA_1RF0RE_1RB1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
