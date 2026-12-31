(* SBC7_17781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=1 *)
Lemma sbc7_17781_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RD1RC_1LE1LF_1LA0LB_1LD1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LD1LC_1RE1RF_1RA0RB_1RD1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17781_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LG1LD_1LA1LF_0LF1RE_0LB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_0RG1RD_1RA1RF_0RF1LE_0RB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17781_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LG1LD_1LA1LF_0LF1RE_0LB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_0RG1RD_1RA1RF_0RF1LE_0RB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17781_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LG1LD_1LA1LF_0LF1RE_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RG1RD_1RA1RF_0RF1LE_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17781_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RB0RA_1LE1LG_1LB1LD_1RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LB0LA_1RE1RG_1RB1RD_1LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17781_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RB0RA_1LE1LG_1LB1LD_1RA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LB0LA_1RE1RG_1RB1RD_1LA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17781_06 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LF_1LE0RD_0RE1LC_1LA0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RF_1RE0LD_0LE1RC_1RA0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17781_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RD_0LA1LE_0LF1LG_1LG0LG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LD_0RA1RE_0RF1RG_1RG0RG_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17781_08 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LD0RC_1RA1LE_1LF1LA_1LB0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_0RD0LC_1LA1RE_1RF1RA_1RB0RG_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17781_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LD0RC_1RA1LE_1LF1LA_1LG---_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_0RD0LC_1LA1RE_1RF1RA_1RG---_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D A [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17781_10 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RA_0RC0RB_1LF0LG_1LC1LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LA_0LC0LB_1RF0RG_1RC1RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17781_11 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RE_1LF1LB_0LE0RB_1LA1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LE_1RF1RB_0RE0LB_1RA1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17781_12 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RE_1LF1LB_0LE0RB_1RE1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LE_1RF1RB_0RE0LB_1LE1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17781_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LA0LF_0LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RA0RF_0RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17781_14 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0RA_1LF1LE_---0LC_1LA0LG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0LA_1RF1RE_---0RC_1RA0RG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
