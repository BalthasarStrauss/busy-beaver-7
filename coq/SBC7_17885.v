(* SBC7_17885.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17885) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17885_00 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_0RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_0LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17885_01 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_1LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_1RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17885_02 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_1LF0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_1RF0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17885_03 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_1RE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_1LE0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17885_04 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_1RE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_1LE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17885_05 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RF_1LB1LE_0LF1LG_0RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_0RD1LF_1RB1RE_0RF1RG_0LA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17885_06 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RG_1LB1LA_0LF0LE_1RB1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LG_1RB1RA_0RF0RE_1LB1RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17885_07 : ~halts (TM_from_str "1RB0RC_0RC1LF_0RD1RC_1LE1LF_1LB---_1LA0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RF_0LD1LC_1RE1RF_1RB---_1RA0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17885_08 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD1LF_0RE1LE_1LB1LC_1RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD1RF_0LE1RE_1RB1RC_1LG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17885_09 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD1LF_1LD1LE_1LB1LC_1RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD1RF_1RD1RE_1RB1RC_1LG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17885_10 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_1LE1RA_1LF1LC_1LG0LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LG0LD_1RE1LA_1RF1RC_1RG0RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17885_11 : ~halts (TM_from_str "1RB0RC_1LA0LA_1RE0LD_0LC1LG_1RF---_1LC0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RA_1LE0RD_0RC1RG_1LF---_1RC0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17885_12 : ~halts (TM_from_str "1RB0RC_1LA0LC_0RD1RC_1LD1LE_0LA0LF_0LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0LD1LC_1RD1RE_0RA0RF_0RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17885_13 : ~halts (TM_from_str "1RB0RC_1LA0LC_0RD1RC_1LE1LF_1LD---_0LA0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0LD1LC_1RE1RF_1RD---_0RA0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17885_14 : ~halts (TM_from_str "1RB0RC_1LA0LC_1RF1LD_1LE---_1LF0LC_0RG0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_1LF1RD_1RE---_1RF0RC_0LG0RF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
