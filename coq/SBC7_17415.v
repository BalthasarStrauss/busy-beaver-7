(* SBC7_17415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17415_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1LE1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1RE1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17415_01 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD1RC_1LE1RC_0LB0RG_1LD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD1LC_1RE1LC_0RB0LG_1RD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17415_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17415_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RC_1LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17415_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17415_05 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_1LG0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_1RG0RD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_17415_06 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD0RA_0LE1LG_1LA---_1LD1LF_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD0LA_0RE1RG_1RA---_1RD1RF_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17415_07 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LE1LD_1RE1LE_1LF0RD_0RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1RE1RD_1LE1RE_1RF0LD_0LA0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17415_08 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RA_0RF---_1LB1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LA_0LF---_1RB1RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17415_09 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RA_0RF---_1LB1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LA_0LF---_1RB1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17415_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RB_0RF---_1LB1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LB_0LF---_1RB1RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17415_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RB_0RF---_1LB1LA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LB_0LF---_1RB1RA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17415_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_1RF---_1LC0RD_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_1LF---_1RC0LD_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17415_13 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LE_0RF---_1LB1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RE_0LF---_1RB1RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17415_14 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1RD_0LE1LF_---1LC_1LB0RC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1LD_0RE1RF_---1RC_1RB0LC_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
