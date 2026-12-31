(* SBC7_12610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12610_00 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD0LG_0RE0LE_0LF1LE_1RB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD0RG_0LE0RE_0RF1RE_1LB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12610_01 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LD1RE_0LE1LD_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12610_02 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RA_0LE---_1RG0RF_1LE0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12610_03 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD0RF_1RE0LE_1LC0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD0LF_1LE0RE_1RC0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12610_04 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1RD_1RG0LE_0RA1LF_0LD1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12610_05 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LG0LD_1LE0RG_1LF---_0LC1LE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_0RG0RD_1RE0LG_1RF---_0RC1RE_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_12610_06 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LF0RD_0LG0RE_1RC0RG_1RC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RF0LD_0RG0LE_1LC0LG_1LC0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12610_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB1RG_1LA0LB_1RA0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12610_08 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LE0RA_0RB0RC_1RD1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RE0LA_0LB0LC_1LD1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12610_09 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LF1RB_0LG0LE_0RF---_1RG1LD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RF1LB_0RG0RE_0LF---_1LG1RD_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12610_10 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LA1RD_0LG0RE_0LF1RB_0RB0LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RA1LD_0RG0LE_0RF1LB_0LB0RC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12610_11 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LG0LD_1LE0RG_1LF---_0LC1LE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RG0RD_1RE0LG_1RF---_0RC1RE_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12610_12 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD1RA_1RE0LF_0LE1RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12610_13 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD1RE_1LG0LE_0RF1LF_0LA0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12610_14 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LD---_1RF0LE_1LA1LF_1RA0RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
