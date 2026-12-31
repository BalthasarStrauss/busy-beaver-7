(* SBC7_15350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15350_00 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LA0LF_1RB1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RA0RF_1LB1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15350_01 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RE_0LE---_0RF1LF_1LA0RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15350_02 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA0LC_1RE0LA_1LC0RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15350_03 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA0RG_1LE1RF_0LF---_0RC1LC_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15350_04 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA1LF_0RE1RB_1LE1LB_0LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LD_1RA1RF_0LE1LB_1RE1RB_0RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_15350_05 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LD---_1LE1RA_1LF0LE_1RB0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LD_1RD---_1RE1LA_1RF0RE_1LB0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15350_06 : ~halts (TM_from_str "1RB1LB_0RC0RE_0RD1LE_1LA0RF_1LF0LB_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LE_0LD1RE_1RA0LF_1RF0RB_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15350_07 : ~halts (TM_from_str "1RB1LB_0RC0RE_0RD1LE_1LA0RF_1LF0RD_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LE_0LD1RE_1RA0LF_1RF0LD_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15350_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LC_0LE0RG_1LA0RC_1RE0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15350_09 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LC_0LE0RG_1LA1LB_1RE0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15350_10 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LC_0LE1RG_1LA0RC_1RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15350_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LC_0LE1RG_1LA0RC_1RE1LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15350_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_0LE0RG_1LA0RC_1RE0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15350_13 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_0LE0RG_1LA0RC_1RE1LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15350_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_0LE0RG_1LA0RC_1RE1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
