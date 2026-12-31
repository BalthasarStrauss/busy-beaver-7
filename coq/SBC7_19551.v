(* SBC7_19551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19551_00 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_1LE1RE_1LB1LB_1RC0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0RD_1RE1LE_1RB1RB_1LC0LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19551_01 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19551_02 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19551_03 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_0LE0LA_0LF1LG_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_0RE0RA_0RF1RG_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19551_04 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_1LE0LA_0LF0LG_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_1RE0RA_0RF0RG_0LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19551_05 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_1LE0LA_0LF1LG_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_1RE0RA_0RF1RG_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19551_06 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LG_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19551_07 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LE0RD_1RC1LD_---1LF_1LG1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LG_1RE0LD_1LC1RD_---1RF_1RG1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19551_08 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE1LG_1LB0RF_0LC1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19551_09 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE1LG_1LF0RF_0LC1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19551_10 : ~halts (TM_from_str "1RB1LD_0LC1LE_0LE0LD_1LC0LG_1LA0RF_1RE1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RE_0RE0RD_1RC0RG_1RA0LF_1LE1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19551_11 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LE1LD_1LC0LC_1LF0RG_1LA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RE_1RE1RD_1RC0RC_1RF0LG_1RA1LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19551_12 : ~halts (TM_from_str "1RB1LD_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19551_13 : ~halts (TM_from_str "1RB1LD_0LC1RC_0LE0LD_1LC1LG_1LA0RF_1RE1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LC_0RE0RD_1RC1RG_1RA0LF_1LE1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19551_14 : ~halts (TM_from_str "1RB1LD_0LC1RD_0RF1LA_1RE0LA_1RC1RG_0LA---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
