(* SBC7_14979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_00 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RF1LD_1LA1LC_---0LC_0RD0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1LF1RD_1RA1RC_---0RC_0LD0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_01 : ~halts (TM_from_str "1RB0RF_0LC1LF_0LA1RD_0RE0LA_1LC1RA_0LE0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_02 : ~halts (TM_from_str "1RB0RF_0LC1LF_0LA1RD_0RE0LD_1LC1RA_0LE0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14979_03 : ~halts (TM_from_str "1RB0RF_0LC1LF_0LE0RD_1LB0RA_1RF0LC_1RA1RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_04 : ~halts (TM_from_str "1RB0RF_0LC1LF_0LE0RD_1LC0RA_1RA0LA_0LD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14979_05 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LA1RD_1RE0LG_0RC0RG_---0LD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_06 : ~halts (TM_from_str "1RB0RF_0LC1LF_1RD0LD_0RE1LB_1LB1RC_0RE1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14979_07 : ~halts (TM_from_str "1RB0RF_0LC1LG_---0RD_1LE1RA_1LF0LG_1RC0LD_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_---0LD_1RE1LA_1RF0RG_1LC0RD_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_08 : ~halts (TM_from_str "1RB0RF_0LC1LG_0LA1RD_0RE0LD_1LC1RA_0LE---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_09 : ~halts (TM_from_str "1RB0RF_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_10 : ~halts (TM_from_str "1RB0RF_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_11 : ~halts (TM_from_str "1RB0RF_0LC1LG_0RF0LD_0LE1LC_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_0LF0RD_0RE1RC_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14979_12 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LA0RD_1LE1LB_1RA1RG_0RC0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1RA0LD_1RE1RB_1LA1LG_0LC0LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_13 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RD1LC_1RA0RE_1RA1LB_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14979_14 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
