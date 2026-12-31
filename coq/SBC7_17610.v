(* SBC7_17610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17610_00 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LG1LD_0LE1RE_1RF0LB_1LA1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1RG1RD_0RE1LE_1LF0RB_1RA1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17610_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1LD_0LE1LF_0RF0RA_1LA0LC_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_---1RD_0RE1RF_0LF0LA_1RA0RC_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17610_02 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RE_1LD1LE_0LA0LA_0LG0LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LE_1RD1RE_0RA0RA_0RG0RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17610_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LB0RD_1LE1RD_1LF1RC_1LC1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RB0LD_1RE1LD_1RF1LC_1RC1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_17610_04 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1LC_1LE0RB_1LA0LF_0LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD1RC_1RE0LB_1RA0RF_0RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17610_05 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1RF_1LE0RB_1LA0LF_0LG---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD1LF_1RE0LB_1RA0RF_0RG---_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17610_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0RB---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0LB---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17610_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_1LB1LF_1LG0RD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_1RB1RF_1RG0LD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17610_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA0LC_0RG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA0RC_0LG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17610_09 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1LD_1LA---_0RA1RB_0LG0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1RD_1RA---_0LA1LB_0RG0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17610_10 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1RD_1LA1LD_0RA0LE_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1LD_1RA1RD_0LA0RE_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17610_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RG_1LE0RA_0LA1LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1LG_1RE0LA_0RA1RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17610_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1LG_---1LA_1LG0LD_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1RG_---1RA_1RG0RD_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17610_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17610_14 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1LG_---1LA_1LG0LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1RG_---1RA_1RG0RD_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
