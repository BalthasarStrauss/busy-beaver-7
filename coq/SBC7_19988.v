(* SBC7_19988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19988_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RA0LD_1LE1RF_0RB1LF_0RA0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1LA0RD_1RE1LF_0LB1RF_0LA0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19988_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RA0LD_1LE1RF_0RD1LF_0RA0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1LA0RD_1RE1LF_0LD1RF_0LA0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19988_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RA0LD_1LE1RF_0RE1LF_0RA0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1LA0RD_1RE1LF_0LE1RF_0LA0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19988_03 : ~halts (TM_from_str "1RB1LG_1LC1RG_0RA1LD_1RE---_1LF1LE_0RA0LC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0LA1RD_1LE---_1RF1RE_0LA0RC_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E F [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19988_04 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0LD_0LA1RE_0RF1RD_1LD1RE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0RD_0RA1LE_0LF1LD_1RD1LE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19988_05 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0LD_0LA1RE_0RF1RD_1LD1RE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0RD_0RA1LE_0LF1LD_1RD1LE_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19988_06 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0RG_0LA1RE_0RF1LG_1LD1RE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0LG_0RA1LE_0LF1RG_1RD1LE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19988_07 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0RG_0LA1RE_0RF1RD_1LD1RE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0LG_0RA1LE_0LF1LD_1RD1LE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19988_08 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0LG_1RE1LF_0RF1RA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD0RG_1LE1RF_0LF1LA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19988_09 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RA_0RA0LE_0LD0LF_1LG0RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LA_0LA0RE_0RD0RF_1RG0LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19988_10 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RA_0RA0LE_0LD0LF_1LG0RE_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LA_0LA0RE_0RD0RF_1RG0LE_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19988_11 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_0RF0LE_1RF0LC_0LA0RB_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19988_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RG_1LE0LD_0LF0LA_1RB0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LG_1RE0RD_0RF0RA_1LB0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19988_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RG_1LE0LD_1LF0LA_0RE0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LG_1RE0RD_1RF0RA_0LE0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19988_14 : ~halts (TM_from_str "1RB1LG_1RC0LB_0LC0LD_1LB0RE_1RF1LF_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RB_0RC0RD_1RB0LE_1LF1RF_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
