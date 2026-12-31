(* SBC7_17868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17868_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RA1LD_1LE0LG_1LF1LD_1LC0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1LA1RD_1RE0RG_1RF1RD_1RC0LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17868_01 : ~halts (TM_from_str "1RB0RB_0LC1RG_---0LD_1LE0RA_1LF0LB_1LA1RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LG_---0RD_1RE0LA_1RF0RB_1RA1LF_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=101110 d1=110110 d1a=- *)
Lemma sbc7_17868_02 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD1RA_1RE0LA_0LF---_1LB1LF_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD1LA_1LE0RA_0RF---_1RB1RF_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17868_03 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE---_0RB1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE---_0LB1RF_1RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17868_04 : ~halts (TM_from_str "1RB0RB_1LC0LA_1LD0LD_0LE0RF_1RA0LB_0LB1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RA_1RD0RD_0RE0LF_1LA0RB_0RB1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17868_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LC1LD_0LE0LG_0RA1LC_1RE1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_1RC1RD_0RE0RG_0LA1RC_1LE1LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17868_06 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE0RD_1RA0LC_0LD1LG_0RD0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE0LD_1LA0RC_0RD1RG_0LD0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17868_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17868_08 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17868_09 : ~halts (TM_from_str "1RB0RB_1LC0RD_0RD1LD_1LE1RA_1LF1LG_1LC0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_0LD1RD_1RE1LA_1RF1RG_1RC0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17868_10 : ~halts (TM_from_str "1RB0RB_1LC0RD_0RD1LD_1LE1RA_1LF1LG_1LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_0LD1RD_1RE1LA_1RF1RG_1RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17868_11 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1LD_0LC0RG_1LF0RF_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_1RE1RD_0RC0LG_1RF0LF_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17868_12 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RD_1RA1LD_1LG1LF_0LA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_1RE1LD_1LA1RD_1RG1RF_0RA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17868_13 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0LG_1LB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0RG_1RB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17868_14 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RD_0LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LD_0RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
