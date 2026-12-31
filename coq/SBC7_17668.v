(* SBC7_17668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17668_00 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RG_1LE---_0LF0LB_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LG_1RE---_0RF0RB_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17668_01 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD1LG_1LE1RB_1RF0LF_1LC1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_0LD1RG_1RE1LB_1LF0RF_1RC1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17668_02 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RG_1LE---_1LA0RA_0LD0LC_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD1LG_1RE---_1RA0LA_0RD0RC_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17668_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_0LE0RA_1LF1LA_1LG1LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_0RE0LA_1RF1RA_1RG1RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17668_04 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LB1LD_1RB---_1LF0RF_0LA1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RB1RD_1LB---_1RF0LF_0RA1RG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17668_05 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1RD_1LA1LD_0RA0LE_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1LD_1RA1RD_0LA0RE_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17668_06 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD---_1LB1RB_0LG1LF_0LE0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD---_1RB1LB_0RG1RF_0RE0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17668_07 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE0LG_---1LA_0LG0LD_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE0RG_---1RA_0RG0RD_1LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17668_08 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD1LD_0RE1LG_1LF1RD_0LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD1RD_0LE1RG_1RF1LD_0RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17668_09 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD0RE_1LD1LA_0LA0LA_1LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD0LE_1RD1RA_0RA0RA_1RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17668_10 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD0RE_1LD1LE_0LA0LA_1LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD0LE_1RD1RE_0RA0RA_1RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17668_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1RB_---1LA_0LG0LD_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_0RG0RD_1LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17668_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1RB_---1LA_1LG0LD_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17668_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD0RD_1LE1LC_0RF0LA_0RA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_0RD0LD_1RE1RC_0LF0RA_0LA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17668_14 : ~halts (TM_from_str "1RB0LF_1LB1LC_0LD1RG_1LE1LC_1LF0LE_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_0RD1LG_1RE1RC_1RF0RE_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
