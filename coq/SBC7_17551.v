(* SBC7_17551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17551_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1RB1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1LB1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17551_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1RD1LE_0RA0LD_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1LD1RE_0LA0RD_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17551_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RA1LE_1LA1LC_0LE0LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LA1RE_1RA1RC_0RE0RE_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17551_03 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE1LB_0LB0RB_0RF1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE1RB_0RB0LB_0LF1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17551_04 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD1RC_1LE0LG_0LB0RF_1LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD1LC_1RE0RG_0RB0LF_1RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17551_05 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17551_06 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LG1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RG1RB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17551_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17551_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_1LG0LE_1LA0RF_0LD1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_1RG0RE_1RA0LF_0RD1RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17551_09 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RC_0LE1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LC_0RE1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17551_10 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RF_0LE1RA_0RA1LC_1LA1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LF_0RE1LA_0LA1RC_1RA1RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17551_11 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE0RC_1LA1LB_0RA---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE0LC_1RA1RB_0LA---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17551_12 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE0RF_1LA1LG_0RA0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE0LF_1RA1RG_0LA0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17551_13 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1RC1LE_1LA1LB_0RA---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1LC1RE_1RA1RB_0LA---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17551_14 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF0LD_0LE---_1LA0RC_1RG0LB_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LF0RD_0RE---_1RA0LC_1LG0RB_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
