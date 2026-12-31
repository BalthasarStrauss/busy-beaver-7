(* SBC7_18042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18042_00 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RA0RD_1RC0RB_0LF1LE_1RF1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18042_01 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD1LC_1RA1RF_0RF0LB_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18042_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_1RE1RA_0RB0RG_1RE0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18042_03 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RG_1RF0LE_1LD1RE_1RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18042_04 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LA_1LE0RE_0LF0LG_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18042_05 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LA_1LE0RE_0LF0LG_1RC1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18042_06 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LC_1LA1RF_1RF1LD_1RC0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18042_07 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1LF_1LE0RB_0LF1LC_1RG0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1RF_1RE0LB_0RF1RC_1LG0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18042_08 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD1LA_1LB0RF_0RF1LD_0LB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD1RA_1RB0LF_0LF1RD_0RB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18042_09 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD1LA_1LB0RF_1RC1LD_0LB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD1RA_1RB0LF_1LC1RD_0RB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18042_10 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD1LA_1LB0RF_1RC1LD_0LE1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD1RA_1RB0LF_1LC1RD_0RE1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_18042_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RF_0RG1LA_0LB1LB_1LF1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LF_0LG1RA_0RB1RB_1RF1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B B [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_18042_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RF_1RG1LA_0LB1LB_1LF1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LF_1LG1RA_0RB1RB_1RF1LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B B [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18042_13 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0LA_1LE1LG_0LF1RC_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD0RA_1RE1RG_0RF1LC_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18042_14 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0RE_0LE---_1LF1RG_1LA0LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD0LE_0RE---_1RF1LG_1RA0RF_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
