(* SBC7_14112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14112_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB0RD_0LA1LF_1LG---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB0LD_0RA1RF_1RG---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14112_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB1LD_0LA1LF_1LG---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB1RD_0RA1RF_1RG---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14112_02 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB1LD_0LA1LF_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB1RD_0RA1RF_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14112_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD0RC_0RE0LB_1LF0RG_1LA0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LD0LC_0LE0RB_1RF0LG_1RA0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14112_04 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RF0RD_0LE---_1LB1RC_0LG0RG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_05 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RE0LD_1LE---_1RF0LB_1LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LE0RD_1RE---_1LF0RB_1RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14112_06 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RE0RD_1LB---_0RF1RA_0RD1LG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_07 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RF0RD_0LE0LD_1LA---_1LC0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LF0LD_0RE0RD_1RA---_1RC0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_08 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LB0RD_1RE0LG_1LA1RB_1LD---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RB0LD_1LE0RG_1RA1LB_1RD---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_09 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LE0RD_1RC0RB_0LG0LF_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RE0LD_1LC0LB_0RG0RF_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_10 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LE0RD_1RC0RB_0LG0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RE0LD_1LC0LB_0RG0RF_1RD---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_11 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LE0RD_1RC0RB_0LG0LF_1LD---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RE0LD_1LC0LB_0RG0RF_1RD---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_12 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RF1LD_1LE1LG_0LC1RA_0RD0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1LF1RD_1RE1RG_0RC1LA_0LD0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14112_13 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RF1LD_1LE1LG_0LC1RA_0RD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1LF1RD_1RE1RG_0RC1LA_0LD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14112_14 : ~halts (TM_from_str "1RB0LF_0LC0RC_---1RD_1RE0RG_1LE1LA_0LD0RA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_---1LD_1LE0LG_1RE1RA_0RD0LA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
