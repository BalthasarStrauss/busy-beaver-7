(* SBC7_20046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_20046_00 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LF0LD_1RE0LB_1RA0RD_0LA1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_20046_01 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LF0LD_1RE0LB_1RA0RG_0LA---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20046_02 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD0LC_0LE0LF_1RA1LD_0RG0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD0RC_0RE0RF_1LA1RD_0LG0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20046_03 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD0LC_0LE1RF_---1LB_1RG1RF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [0] [1] [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_04 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_0LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_0RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_0LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_0RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_06 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_0LG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_0RG0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_07 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_08 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_09 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_10 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20046_11 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20046_12 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20046_13 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_20046_14 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.
