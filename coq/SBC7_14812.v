(* SBC7_14812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_00 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE0LC_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE0RC_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_01 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE1LE_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_02 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE1RE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE1LE_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14812_03 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LD1LC_0LE0LA_1RA0LF_1LG---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1RD1RC_0RE0RA_1LA0RF_1RG---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14812_04 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LD1LC_0LE0LA_1RA0LF_1LG---_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1RD1RC_0RE0RA_1LA0RF_1RG---_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14812_05 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LE0RD_1RE---_0LF1RG_0LG1LB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_06 : ~halts (TM_from_str "1RB0RE_0LC0RE_1RE0LD_0RC0LF_1LD1LG_1LA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1LE0RD_0LC0RF_1RD1RG_1RA---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_07 : ~halts (TM_from_str "1RB0RE_0LC0RE_1RE0LD_0RC0LF_1LD1LG_1LA---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1LE0RD_0LC0RF_1RD1RG_1RA---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_08 : ~halts (TM_from_str "1RB0RE_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_09 : ~halts (TM_from_str "1RB0RE_0LC0RE_1RG0LD_1LA---_0RF1LG_1LC1LA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1LG0RD_1RA---_0LF1RG_1RC1RA_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_10 : ~halts (TM_from_str "1RB0RE_0LC0RE_1RG0LD_1LA---_1RF1LG_1LG0RE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1LG0RD_1RA---_1LF1RG_1RG0LE_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14812_11 : ~halts (TM_from_str "1RB0RE_0LC0RE_1RG0LD_1LE---_1RF0LB_1LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_1LG0RD_1RE---_1LF0RB_1RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_12 : ~halts (TM_from_str "1RB0RE_0LC0RF_0LG1LD_0RA---_1LA0LB_1LC0RC_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LF_0RG1RD_0LA---_1RA0RB_1RC0LC_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_14812_13 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RD0LD_1RA1LE_0LF0RB_0RG1RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14812_14 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LF_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
