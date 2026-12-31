(* SBC7_15519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB0RF_0LD0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB0LF_0RD0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_0LB0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_0RB0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_0LB0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_0RB0LE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_0LF1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_0RF1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_0RF0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_0LF0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_1RE0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_1LE0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_1RE1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_1LE1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1RF_0LG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1LF_0RG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1RF_0LG---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1LF_0RG---_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1RF_1LG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1LF_1RG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RF0RC_0RC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LF0LC_0LC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RF1LA_0RC1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LF1RA_0LC1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LD_0LF1LE_1RE0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RD_0RF1RE_1LE0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LD_1RB1LF_0LB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RD_1LB1RF_0RB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15519_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LF_1RB0RC_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RF_1LB0LC_0LC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
