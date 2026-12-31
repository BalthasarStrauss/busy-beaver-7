(* SBC7_15794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15794_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RE_0LF0RC_0RD0RG_1LC1LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LD0LE_0LG0RE_1LF0RA_0LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0RD0RE_0RG0LE_1RF0LA_0RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LD0RA_0LE1LA_1LB1RF_0RG---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LB_1LE0RF_0LA0LA_0LG1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0RB_1RE0LF_0RA0RA_0RG1RF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LB_1LE0RF_0LA0LA_1LG1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0RB_1RE0LF_0RA0RA_1RG1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LB_1LE0RG_1RF0LA_---1LE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0RB_1RE0LG_1LF0RA_---1RE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0RG_1LE0RG_1RF0LA_---1LE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0LG_1RE0LG_1LF0RA_---1RE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0RG_1LE1LF_0LA0LA_0RC---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0LG_1RE1RF_0RA0RA_0LC---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RA_1LE0RG_1RF0LA_---1LE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD1LA_1RE0LG_1LF0RA_---1RE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15794_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RC_0RB0RB_1LF0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LC_0LB0LB_1RF0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15794_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RC_1RA0RB_1LF0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LC_1LA0LB_1RF0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15794_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RG_0RD0LC_---1RF_1RF0RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15794_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LC0RA_0LA0LG_---1RF_0RD1LB_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15794_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RA_1RB0LA_---1LF_1RG1RA_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15794_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
