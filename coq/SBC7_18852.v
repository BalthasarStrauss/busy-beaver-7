(* SBC7_18852.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18852) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18852_00 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE0LG_1RA1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18852_01 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE0RE_1RA1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18852_02 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE1LA_1RA1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18852_03 : ~halts (TM_from_str "1RB0RB_0LC0LC_1RD1LC_1RE1LB_1RB1RF_0RA0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18852_04 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RE1LD_1LB1LE_0RA1LG_0RC1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LE1RD_1RB1RE_0LA1RG_0LC1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18852_05 : ~halts (TM_from_str "1RB0RB_0LC0LG_0LF0RD_1RE1LC_1RF0RA_1RC1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18852_06 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE0RD_1RC1LD_0RD1LF_1LB---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RE0LD_1LC1RD_0LD1RF_1RB---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18852_07 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE0RD_1RC1LD_1RC1LF_1LB---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RE0LD_1LC1RD_1LC1RF_1RB---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18852_08 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE0RD_1RC1LE_1RC1LF_1LB---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RE0LD_1LC1RE_1LC1RF_1RB---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18852_09 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE1RD_0RE0LB_1LF0RF_0LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RE1LD_0LE0RB_1RF0LF_0RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18852_10 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LF_0LC0LB_0RA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RF_0RC0RB_0LA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18852_11 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LF_0LC0LE_0RA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RF_0RC0RE_0LA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18852_12 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1RA0LF_0RD1LC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18852_13 : ~halts (TM_from_str "1RB0RB_0LC0RC_1LF1RD_0RE0LG_1LA1RE_0LD---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18852_14 : ~halts (TM_from_str "1RB0RB_0LC0RD_1LA1RC_1LE1RF_0LF---_0RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
