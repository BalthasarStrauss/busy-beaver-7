(* SBC7_17874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17874_00 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_0LA0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_0RA0RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17874_01 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_1LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_1RB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_17874_02 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_1LB0RA_1RF0LB_1LG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_1RB0LA_1LF0RB_1RG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17874_03 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_1LB0RA_1RF0LF_1LE1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_1RB0LA_1LF0RF_1RE1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17874_04 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_1LB0RA_1RF0LF_1LE1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_1RB0LA_1LF0RF_1RE1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17874_05 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_1LB0RA_1RF0LF_1LG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_1RB0LA_1LF0RF_1RG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17874_06 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_1LB0RA_1RF0LG_1LE1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_1RB0LA_1LF0RG_1RE1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_17874_07 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_1LB0RA_1RF1LF_1LG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_1RB0LA_1LF1RF_1RG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_17874_08 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LE_0RE0RA_1RF0LF_1LE1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RE_0LE0LA_1LF0RF_1RE1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17874_09 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LE_1LE0RA_1LG1LF_1RG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RE_1RE0LA_1RG1RF_1LG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17874_10 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LE_1LE0RA_1RF0LF_1LE1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RE_1RE0LA_1LF0RF_1RE1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17874_11 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RG_1LE0RA_1LF0LD_0LA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LG_1RE0LA_1RF0RD_0RA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17874_12 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RG_1LE0RA_1LF0LD_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LG_1RE0LA_1RF0RD_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17874_13 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LF1LB_1LG0LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RF1RB_1RG0RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17874_14 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1RE0RA_1LB0RG_1LE1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_1LE0LA_1RB0LG_1RE1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.
