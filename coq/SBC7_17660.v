(* SBC7_17660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17660_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA---_1LF0RA_0LA1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA---_1RF0LA_0RA1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17660_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RD_0RA1LG_0LF---_0LA1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LD_0LA1RG_0RF---_0RA1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17660_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA0RG_0LA1RC_1LB1LF_1RC---_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RA0LG_0RA1LC_1RB1RF_1LC---_1LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17660_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0RA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0LA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17660_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1LG_1LE0LF_0RA0LC_0LE1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1RG_1RE0RF_0LA0RC_0RE1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17660_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17660_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LF_0LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RF_0RA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17660_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LG_0LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RG_0RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17660_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LG_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RG_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17660_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA1RG_1LF0RC_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA1LG_1RF0LC_0RA0RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17660_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA1RG_1LF1LD_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA1LG_1RF1RD_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17660_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1LF_1LA0LG_1LC0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1RF_1RA0RG_1RC0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17660_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1LF_1LA1RB_1LC0LE_0LB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1RF_1RA1LB_1RC0RE_0RB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17660_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_0LD0RE_1LE1LG_0LF1RB_0RG1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_0RD0LE_1RE1RG_0RF1LB_0LG1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E E D [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17660_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1RE1RB_1LF1LE_1RD1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1LE1LB_1RF1RE_1LD1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
