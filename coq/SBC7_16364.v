(* SBC7_16364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16364_00 : ~halts (TM_from_str "1RB1LF_0LC1LC_1RF0LD_1LE0RC_0RA0LE_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_01 : ~halts (TM_from_str "1RB1LF_0LC1LD_---0RD_1RE0LG_1LA1RB_1RF0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_---0LD_1LE0RG_1RA1LB_1LF0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_02 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA0RD_1RE0LC_1LA0LG_0RE---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA0LD_1LE0RC_1RA0RG_0LE---_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_03 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_0RF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_0LF0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_04 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_0RG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_0LG---_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_05 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_1RF0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_1LF0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_06 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_1RG---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_1LG---_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16364_07 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA0RD_1RE0LC_1LF1RB_0RF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA0LD_1LE0RC_1RF1LB_0LF0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16364_08 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE1RD_0RC0LF_0LA0RA_1LE1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE1LD_0LC0RF_0RA0LA_1RE1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16364_09 : ~halts (TM_from_str "1RB1LF_0LC1LD_1RE1RD_0RC0LF_0LA0RA_1LE1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1LE1LD_0LC0RF_0RA0LA_1RE1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16364_10 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16364_11 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LG_1LC0RC_0RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RG_1RC0LC_0LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_16364_12 : ~halts (TM_from_str "1RB1LF_0LC1LE_0RD0RB_1LA0RE_1LG0RA_0LG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0LD0LB_1RA0LE_1RG0LA_0RG---_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16364_13 : ~halts (TM_from_str "1RB1LF_0LC1LE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16364_14 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LA1RD_0RE0LG_1LC1RB_0LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_0RA1LD_0LE0RG_1RC1LB_0RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
