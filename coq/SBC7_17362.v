(* SBC7_17362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17362_00 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_1RB0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_1LB0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17362_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD1RF_1LE0RA_0LA1LE_1LF1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_0RD1LF_1RE0LA_0RA1RE_1RF1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17362_02 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0LA_1RF1LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0RA_1LF1RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17362_03 : ~halts (TM_from_str "1RB0LD_1LC---_1RG1RA_0LE0LE_1LF1LC_1LC1LA_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LG1LA_0RE0RE_1RF1RC_1RC1RA_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17362_04 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_1LB1RE_1LA0RF_1RE0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_1RB1LE_1RA0LF_1LE0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17362_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LB_1LA0LG_1RB0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RB_1RA0RG_1LB0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17362_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LF_1RB1LA_1LG0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA1RF_1LB1RA_1RG0LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17362_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA0LD_1LE0LG_1LA0LC_1RB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA0RD_1RE0RG_1RA0RC_1LB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17362_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_0LE1LC_1LA0LE_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LE1RD_0RE1RC_1RA0RE_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17362_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_0LC1LE_1LB0LG_0RA1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0LD_0RC1RE_1RB0RG_0LA1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17362_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RF0LD_1LE1LB_1LC0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LF0RD_1RE1RB_1RC0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17362_11 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RA1RD_1LE0RB_0LG1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LA1LD_1RE0LB_0RG1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17362_12 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LD1LC_0RE0LB_1LF---_1RG0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0RD1RC_0LE0RB_1RF---_1LG0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17362_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LG1LD_1LA1LF_0LF1RE_0LB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RG1RD_1RA1RF_0RF1LE_0RB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17362_14 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LD0RC_1RA1LE_1LF1LA_1LG---_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_0RD0LC_1LA1RE_1RF1RA_1RG---_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D A [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
