(* SBC7_17663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17663_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RD_1RB0LA_1LF0LG_0LA1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LD_1LB0RA_1RF0RG_0RA1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17663_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LF_1LA1LE_1LF---_0LG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RF_1RA1RE_1RF---_0RG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17663_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LG_0LA0LA_1LA1LC_0RD1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RG_0RA0RA_1RA1RC_0LD1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17663_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RF_0LA0LA_1LA1LC_0RD1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LF_0RA0RA_1RA1RC_0LD1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17663_04 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1LF_0RE0RG_0LA0RF_1LE1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD1RF_0LE0LG_0RA0LF_1RE1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17663_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1LG_1LF---_1RB0LC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1RG_1RF---_1LB0RC_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17663_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LA0RA_1RE1LF_0RD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RA0LA_1LE1RF_0LD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17663_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE1LG_1RB0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE1RG_1LB0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17663_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE1LF_0RD0LG_1RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE1RF_0LD0RG_1LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17663_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA1LD_1RA---_0LC0LF_1LG0RC_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA1RD_1LA---_0RC0RF_1RG0LC_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17663_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0RC0LF_0LC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0LC0RF_0RC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17663_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_1RA0LF_1RG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_1LA0RF_1LG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17663_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF0LG_1LA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF0RG_1RA1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17663_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1LA_0LG0LF_---0LD_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1RA_0RG0RF_---0RD_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17663_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC0LF_1LG0RD_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC0RF_1RG0LD_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
