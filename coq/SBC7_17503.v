(* SBC7_17503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17503_00 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LD_0LE0RA_0RG1RF_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RD_0RE0LA_0LG1LF_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17503_01 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0LD_1LB0RA_1RF0LF_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0RD_1RB0LA_1LF0RF_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17503_02 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0LD_1LB1RB_1LF0RA_1LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0RD_1RB1LB_1RF0LA_1RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17503_03 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_0LA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_0RA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17503_04 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RG_1LE0RA_1LF0LD_0LA0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LG_1RE0LA_1RF0RD_0RA0RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17503_05 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LB_1RE0RC_1LB1LA_0LG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RB_1LE0LC_1RB1RA_0RG0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17503_06 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LE_1LE0RA_1LB0LD_0LG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RE_1RE0LA_1RB0RD_0RG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17503_07 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LE_1LE0RA_1LB0LD_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RE_1RE0LA_1RB0RD_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17503_08 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LB_1LE0RG_1LC0LF_0LE---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RB_1RE0LG_1RC0RF_0RE---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17503_09 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LE_1LE0RA_1LB0LF_1LE---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RE_1RE0LA_1RB0RF_1RE---_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17503_10 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LE_1LE0RA_1LB0LF_1LE---_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RE_1RE0LA_1RB0RF_1RE---_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17503_11 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD1RG_1LE0RA_1LF0LD_0LA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD1LG_1RE0LA_1RF0RD_0RA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17503_12 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_1RB0LF_1LC---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_1LB0RF_1RC---_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17503_13 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_1RB0LF_1LC---_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_1LB0RF_1RC---_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17503_14 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LG_1LE1RB_1RB0LF_1LC---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RG_1RE1LB_1LB0RF_1RC---_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
