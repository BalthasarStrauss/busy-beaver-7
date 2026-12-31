(* SBC7_19965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19965_00 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0LD_0RE0LE_1RF1RC_1LG1RA_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19965_01 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD1LA_1RE1RE_1LB1RF_0LF0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD1RA_1LE1LE_1RB1LF_0RF0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19965_02 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RE1LD_1LA1RB_1LC0RF_1RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19965_03 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LB1LD_1LE1LA_1RE0RF_0RC1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RC_1RB1RD_1RE1RA_1LE0LF_0LC1LF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19965_04 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LC1LD_1LE1LA_1RE0RF_0RC1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RC_1RC1RD_1RE1RA_1LE0LF_0LC1LF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19965_05 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD0LB_0LA0RE_1RF0LC_0RD0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19965_06 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD0LB_0LA0RE_1RF0LD_0RD0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19965_07 : ~halts (TM_from_str "1RB1LG_1LC0LD_0LE1LA_0LA0RC_0RF---_1RA---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_0RE1RA_0RA0LC_0LF---_1LA---_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19965_08 : ~halts (TM_from_str "1RB1LG_1LC0LD_0LF1LA_0LA0RE_1LF1RA_0RE---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_0RF1RA_0RA0LE_1RF1LA_0LE---_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B A [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19965_09 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RB1LB_1LA1LE_1RF1RB_1RC0RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_0LB1RB_1RA1RE_1LF1LB_1LC0LE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19965_10 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RD1RC_1LD1LE_1LF1LA_1RF0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_0LD1LC_1RD1RE_1RF1RA_1LF0LC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19965_11 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RF1RD_0LA1RE_0LF---_1LD1RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_0LF1LD_0RA1LE_0RF---_1RD1LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19965_12 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RF1RD_0LA1RE_0RF---_1LD1RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_0LF1LD_0RA1LE_0LF---_1RD1LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19965_13 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_---1RE_1RF---_1LB0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RA0RC_---1LE_1LF---_1RB0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19965_14 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_---1RE_1RF1LE_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RA0RC_---1LE_1LF1RE_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
