(* SBC7_17786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17786_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RF_0LA0LG_1RA1LC_0LE0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LF_0RA0RG_1LA1RC_0RE0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17786_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA0LG_1LF1RC_0RE---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA0RG_1RF1LC_0LE---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17786_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_0LF1LC_1LA1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RA_1RD1LE_0RF1RC_1RA1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17786_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0LC_0RE0RD_0LB1LF_1LA---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0RC_0LE0LD_0RB1RF_1RA---_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17786_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_1LA---_1LF0RG_0LG0LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_1RA---_1RF0LG_0RG0RB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17786_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF1LF_1LA0LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF1RF_1RA0RD_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17786_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0RG_0LA1RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0LG_0RA1LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17786_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD1LD_0LA1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD1RD_0RA1LB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17786_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1LA1LF_1LD1LD_0LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RA_1RA1RF_1RD1RD_0RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17786_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA0LE_1LC0RA_1RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA0RE_1RC0LA_1LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17786_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0RA_1LA0LA_1LF1LG_0LA0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_0LD0LA_1RA0RA_1RF1RG_0RA0RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17786_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0LG_1LB---_1LF0LB_0LC1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0RG_1RB---_1RF0RB_0RC1LF_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17786_12 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RA_1LA0RG_1LF0RD_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0LA_1RA0LG_1RF0LD_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17786_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD0RA_1LE1RD_1LF1LA_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD0LA_1RE1LD_1RF1RA_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17786_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0LA0LA_1LA1LC_0RD1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LF_0RA0RA_1RA1RC_0LD1RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.
