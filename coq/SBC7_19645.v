(* SBC7_19645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_00 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LF_0LF0LF_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RF_0RF0RF_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_01 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LF_0LF0RA_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RF_0RF0LA_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_02 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LF_0LF0RD_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RF_0RF0LD_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_03 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LF_0LF0RF_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RF_0RF0LF_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_04 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_0LF0LB_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_0RF0RB_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_05 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_0LF0LB_0RG1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_0RF0RB_0LG1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_06 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_0LF0RD_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_0RF0LD_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_07 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_0LF0RF_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_0RF0LF_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19645_08 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_1RA0LF_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_1LA0RF_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19645_09 : ~halts (TM_from_str "1RB1LE_0LC0RA_1RE0RD_0RE1RB_1LC1LF_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1LE0LD_0LE1LB_1RC1RF_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19645_10 : ~halts (TM_from_str "1RB1LE_0LC0RB_0LF1RD_0RE0LB_1LF0RF_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LB_0RF1LD_0LE0RB_1RF0LF_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19645_11 : ~halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19645_12 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LD0LC_1LA0LA_0RF---_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LB_1RD0RC_1RA0RA_0LF---_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19645_13 : ~halts (TM_from_str "1RB1LE_0LC0RC_0LA1RD_0RE---_1LF1LG_0LA1RG_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LC_0RA1LD_0LE---_1RF1RG_0RA1LG_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19645_14 : ~halts (TM_from_str "1RB1LE_0LC0RC_0LA1RD_0RE0LF_1LC1LF_0RB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LC_0RA1LD_0LE0RF_1RC1RF_0LB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
