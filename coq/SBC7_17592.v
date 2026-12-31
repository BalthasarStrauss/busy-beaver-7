(* SBC7_17592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17592_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LE_1LA1RE_0LF1LG_---1LD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RE_1RA1LE_0RF1RG_---1RD_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_17592_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RG_1LA1LE_1RC0LF_1LC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LG_1RA1RE_1LC0RF_1RC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17592_02 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RE_1LB0LD_1LC0RB_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD1LE_1RB0RD_1RC0LB_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17592_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_1LE0RG_0RC0LF_1LD0LA_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LD1LD_1RE0LG_0LC0RF_1RD0RA_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17592_04 : ~halts (TM_from_str "1RB0LD_0LC0LC_1LF0RD_1RE1LG_0RC0LF_1LD1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_1RF0LD_1LE1RG_0LC0RF_1RD1LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17592_05 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_1RE1LB_1LC0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_1LE1RB_1RC0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17592_06 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RD1LA_1LE0RF_1LC0LE_1RB0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LC_1LD1RA_1RE0LF_1RC0RE_1LB0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17592_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1LE1LG_0RF1LA_1LF1LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_---1RD_1RE1RG_0LF1RA_1RF1RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17592_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LG1LD_1LE0RF_0RD---_1LB0RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_0RG1RD_1RE0LF_0LD---_1RB0LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17592_09 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17592_10 : ~halts (TM_from_str "1RB0LD_0LC1LE_---1LD_1RE1RF_1RF0LB_1RG1LA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RE_---1RD_1LE1LF_1LF0RB_1LG1RA_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17592_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_0LD0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_0RD0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17592_12 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RF_1LE1LB_0LF1LG_1RD0LA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0LD0LF_1RE1RB_0RF1RG_1LD0RA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17592_13 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0LE_0LE1RB_0RF1LF_0RG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0RE_0RE1LB_0LF1RF_0LG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17592_14 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1RB_0RA1LF_0LA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LB_0LA1RF_0RA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
