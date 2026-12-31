(* SBC7_17420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17420_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RB1LD_1LE0LG_0LB0LD_0LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LB1RD_1RE0RG_0RB0RD_0RA1LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17420_01 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD0RE_0LF0LE_0LG0LC_0LB1LF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RA_1RD0LE_0RF0RE_0RG0RC_0RB1RF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17420_02 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0LA_1RE0LE_0RD1LC_0LG0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0RA_1LE0RE_0LD1RC_0RG0RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17420_03 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0LA_0RD1LE_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0RA_0LD1RE_0RA1RF_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17420_04 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RE1LD_0LE0LC_1LF0LG_---1RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RB1LC_1LE1RD_0RE0RC_1RF0RG_---1LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17420_05 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RD1LC_0LF0LE_0LC1LD_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LD1RC_0RF0RE_0RC1RD_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17420_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RA_1LE0LD_1LA0LG_0LC1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LA_1RE0RD_1RA0RG_0RC1LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17420_07 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17420_08 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0LA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0RA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17420_09 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD1RB_1LE1RG_1LB0LF_0LE---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD1LB_1RE1LG_1RB0RF_0RE---_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17420_10 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LF1LB_1LG0LE_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RF1RB_1RG0RE_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17420_11 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LE_1LE0RA_1LB0LD_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RE_1RE0LA_1RB0RD_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17420_12 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17420_13 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LE_1LE0RA_1LB0LD_0LG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RE_1RE0LA_1RB0RD_0RG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17420_14 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LE_1LE0RA_1LB0LF_1LE---_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RE_1RE0LA_1RB0RF_1RE---_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
