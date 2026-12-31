(* SBC7_17482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17482_00 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LD_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RD_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17482_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0RG_1LF0RC_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0LG_1RF0LC_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17482_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0RG_1LF0RC_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0LG_1RF0LC_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17482_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1RE0LG_1LF1LE_0LD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1LE0RG_1RF1RE_0RD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17482_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_0RD1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_0LD1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_17482_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17482_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LG_1LD1LD_1RD0RA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RG_1RD1RD_1LD0LA_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17482_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_1LA0LB_1LF1LG_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LA_1RA0RB_1RF1RG_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17482_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RA_1LA0RG_1LF1LF_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD0LA_1RA0LG_1RF1RF_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17482_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA---_1LF0RG_0LG1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA---_1RF0LG_0RG1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17482_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RA_1LF---_1RD0LG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RA0LA_1RF---_1LD0RG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17482_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_1LA---_1LF0RA_0LG1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_1RA---_1RF0LA_0RG1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17482_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0LD_1RF1LC_0LG1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LF_0RA0RD_1LF1RC_0RG1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17482_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0LD_0LA0RF_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0RD_0RA0LF_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17482_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0LD_0LA1RB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0RD_0RA1LB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
