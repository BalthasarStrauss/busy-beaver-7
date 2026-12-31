(* SBC7_17877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_17877_00 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LD_0RE0RA_1LF---_1LB0LE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RD_0LE0LA_1RF---_1RB0RE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17877_01 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LE_1LE0RA_1LB0LF_1LE---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RE_1RE0LA_1RB0RF_1RE---_1LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17877_02 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LE_1LE0RA_1LB1LF_0RG---_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RE_1RE0LA_1RB1RF_0LG---_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17877_03 : ~halts (TM_from_str "1RB0RC_0LA0RA_1RD1LF_1LE1RA_1LF0LE_1LB1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1LD1RF_1RE1LA_1RF0RE_1RB1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17877_04 : ~halts (TM_from_str "1RB0RC_0LA0RC_1RD1LE_0RE1RB_0LF0LG_1LC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_1LD1RE_0LE1LB_0RF0RG_1RC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17877_05 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LD0LF_0LE1RF_1RF1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LD_1RD0RF_0RE1LF_1LF1RC_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17877_06 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LD1RF_0LE1RF_1LA0LG_1RA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LD_1RD1LF_0RE1LF_1RA0RG_1LA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17877_07 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0LE_1LE0RA_1LG0LF_1LE---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0RE_1RE0LA_1RG0RF_1RE---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17877_08 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0RG_1LE0RA_1LF0LD_0LA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0LG_1RE0LA_1RF0RD_0RA0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17877_09 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0RG_1LE0RA_1LF0LD_0LA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0LG_1RE0LA_1RF0RD_0RA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17877_10 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0RG_1LE0RA_1LF0LD_0LA0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0LG_1RE0LA_1RF0RD_0RA0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17877_11 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0RG_1LE0RA_1LF0LD_0LA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0LG_1RE0LA_1RF0RD_0RA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17877_12 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD1RG_1LE0RA_1LF0LD_0LA0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD1LG_1RE0LA_1RF0RD_0RA0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17877_13 : ~halts (TM_from_str "1RB0RC_0LA1LB_0LD0LA_0RE0LG_1RF0LC_1LD0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_0RD0RA_0LE0RG_1LF0RC_1RD0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17877_14 : ~halts (TM_from_str "1RB0RC_0LA1LB_0LD1RF_0RE0LG_1RF0LC_1LD0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_0RD1LF_0LE0RG_1LF0RC_1RD0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
