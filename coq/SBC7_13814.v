(* SBC7_13814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_00 : ~halts (TM_from_str "1RB0LE_0LC0LF_0RD1RD_0LE0RF_1RF1LB_0RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_01 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0LG_1LB1RG_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0RG_1RB1LG_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13814_02 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LE0RD_1RC1LD_0RA1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RE0LD_1LC1RD_0LA1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13814_03 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0LD_1LE0RC_0RF1LG_1LD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1LE0RD_1RE0LC_0LF1RG_1RD1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13814_04 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RF_1RB1LG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13814_05 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC0RB_1LA1RA_---0LG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_13814_06 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_1RC0LB_1LA0RC_---1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C E [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_07 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RG0LD_0LE0RD_1RF1LB_1RG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1LG0RD_0RE0LD_1LF1RB_1LG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_08 : ~halts (TM_from_str "1RB0LE_0LC0LG_0LA0RD_1LE1RG_1LF---_1RC1RB_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_0RA0LD_1RE1LG_1RF---_1LC1LB_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_09 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_0LF---_1RA0RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_0RF---_1LA0LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_10 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1LF---_1RC1RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1RF---_1LC1LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_11 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1LF---_1RC1RD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1RF---_1LC1LD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13814_12 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1LF---_1RC1RD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1RF---_1LC1LD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13814_13 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RE1LD_1LE1RB_0RF1LB_1RB1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LE1RD_1RE1LB_0LF1RB_1LB1LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13814_14 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
