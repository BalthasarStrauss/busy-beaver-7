(* SBC7_19900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19900_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_1LG1RD_0LD0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_1RG1LD_0RD0RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19900_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_1RA1RD_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_1LA1LD_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19900_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_1RB1RD_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_1LB1LD_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19900_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG0LD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_19900_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA0LF_1RA0LF_1RD0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19900_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1RA_1LB0RA_0LE0LG_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1LA_1RB0LA_0RE0RG_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_19900_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LE0RE_0RA0LG_1RB0LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_1RE0LE_0LA0RG_1LB0RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19900_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1RB1RF_0RG1RB_1LC0LA_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19900_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA0LD_1LA0LD_1LB0RA_0LE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA0RD_1RA0RD_1RB0LA_0RE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19900_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA0RD_1LA0RB_0RB1RC_0LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA0LD_1RA0LB_0LB1LC_0RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19900_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1RD_0LB1LE_0RB1RC_0LG0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1LD_0RB1RE_0LB1LC_0RG0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19900_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1RD_0LB1RD_0RB1LF_0LG0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1LD_0RB1LD_0LB1RF_0RG0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19900_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1RD_0LB1RD_0RB1RC_0LG0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1LD_0RB1LD_0LB1LC_0RG0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19900_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1RD_0RB1LE_0LC1RC_0LG0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1LD_0LB1RE_0RC1LC_0RG0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19900_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1RD_0RB1LE_0RB1RC_0LG0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1LD_0LB1RE_0LB1LC_0RG0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
