(* SBC7_12870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12870_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RG0LD_1RE---_0LF1RE_1LE1LA_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LG0RD_1LE---_0RF1LE_1RE1RA_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12870_01 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE---_1LA1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12870_02 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RF1LD_1LE0RE_0LC1RG_0RD---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LF1RD_1RE0LE_0RC1LG_0LD---_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12870_03 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_1LE0RE_0LC1RF_0RD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_1RE0LE_0RC1LF_0LD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12870_04 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RG1LD_1LE0LA_1LF1RD_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LG1RD_1RE0RA_1RF1LD_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12870_05 : ~halts (TM_from_str "1RB0LB_0LC1RB_1LE1LD_1LA0RE_0LG1RF_0RB1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1RE1RD_1RA0LE_0RG1LF_0LB1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12870_06 : ~halts (TM_from_str "1RB0LB_0LC1RB_1RE1LD_1LE0RF_0RA1LG_---1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1LE1RD_1RE0LF_0LA1RG_---1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_12870_07 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_1RE0RF_0LD0LG_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12870_08 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RF0LD_1LA---_0LE0RF_1RG1LE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LF0RD_1RA---_0RE0LF_1LG1RE_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12870_09 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RG0LD_1LA---_1LF1LA_0LD0RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LG0RD_1RA---_1RF1RA_0RD0LG_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12870_10 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_0LF1LA_1RG0RF_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_0RF1RA_1LG0LF_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12870_11 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_1LF0RF_0LD0RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_1RF0LF_0RD0LG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=010111 d1a=- *)
Lemma sbc7_12870_12 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LC1LD_0LE0LA_1LA0RA_0RC0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RC1RD_0RE0RA_1RA0LA_0LC0LG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12870_13 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RF1LD_1LE0RB_0LC1LG_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LF1RD_1RE0LB_0RC1RG_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12870_14 : ~halts (TM_from_str "1RB0LB_0LC1RG_0RD1RD_0RE0RC_1LF1RA_0LA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.
