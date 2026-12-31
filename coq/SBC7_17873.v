(* SBC7_17873.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17873) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17873_00 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LE_1LC0RG_0LF---_1LB1RD_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RE_1RC0LG_0RF---_1RB1LD_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17873_01 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RB_1LE0RG_1LB0LF_0LE---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LB_1RE0LG_1RB0RF_0RE---_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17873_02 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RC_1LE0RG_1LB0LF_0LE---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LC_1RE0LG_1RB0RF_0RE---_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17873_03 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RE_1LE0RG_1LB0LF_0LE---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LE_1RE0LG_1RB0RF_0RE---_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17873_04 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RE_1LE0RG_1LB0LF_0LE---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LE_1RE0LG_1RB0RF_0RE---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_17873_05 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD1LD_0LE0RA_0RG1RF_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD1RD_0RE0LA_0LG1LF_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_17873_06 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD1LD_1LE0RA_0LG0LF_1LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD1RD_1RE0LA_0RG0RF_1RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17873_07 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD1RB_1LE0RG_1LB0LF_0LE---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD1LB_1RE0LG_1RB0RF_0RE---_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17873_08 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD0RC_1LE0RG_1LG1LF_1LB---_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD0LC_1RE0LG_1RG1RF_1RB---_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17873_09 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD1RB_1LE0RG_1LG1LF_1LB---_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD1LB_1RE0LG_1RG1RF_1RB---_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17873_10 : ~halts (TM_from_str "1RB0RC_0LA0LE_0LD1LG_0RE---_1RF0LF_1LG0RA_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_0RD1RG_0LE---_1LF0RF_1RG0LA_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17873_11 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0LG_1LE0RA_1LG0LF_1LE---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0RG_1RE0LA_1RG0RF_1RE---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17873_12 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0LG_1LE0RA_1RD0LF_1LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0RG_1RE0LA_1LD0RF_1RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17873_13 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_0LA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_0RA0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17873_14 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_0LA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_0RA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
