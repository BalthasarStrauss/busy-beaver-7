(* SBC7_16343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16343_00 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA0RD_1RE0LC_1LA1RG_1RB---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA0LD_1LE0RC_1RA1LG_1LB---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_01 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_1LC0RC_1LC0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_1RC0LC_1RC0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_02 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_1LC0RC_1LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_1RC0LC_1RC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_03 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_1LC0RC_1LC0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_1RC0LC_1RC0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_04 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LD1RC_0LA1RE_0RF0LB_1LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RD1LC_0RA1LE_0LF0RB_1RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16343_05 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LE0LD_0RB0RF_0RA1LB_1RD0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1RE0RD_0LB0LF_0LA1RB_1LD0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16343_06 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LE0LD_0RB0RF_0RA1LB_1RD1LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1RE0RD_0LB0LF_0LA1RB_1LD1RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_07 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RC0RD_1RE---_1LA0RG_1RB0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1LC0LD_1LE---_1RA0LG_1LB0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_08 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RC0RD_1RE---_1LA0RG_1RB1LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1LC0LD_1LE---_1RA0LG_1LB1RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_09 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE---_1LA0RG_1RB0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1LD0LD_1LE---_1RA0LG_1LB0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16343_10 : ~halts (TM_from_str "1RB1LF_0LC0RA_0LA1RD_0RE0LG_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_0RA1LD_0LE0RG_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_16343_11 : ~halts (TM_from_str "1RB1LF_0LC0RA_0LD1LC_1RE1LB_0RF---_0RG0LC_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_0RD1RC_1LE1RB_0LF---_0LG0RC_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16343_12 : ~halts (TM_from_str "1RB1LF_0LC0RA_0LG0RD_0RE---_1LF1LA_0LC1LC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_0RG0LD_0LE---_1RF1RA_0RC1RC_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16343_13 : ~halts (TM_from_str "1RB1LF_0LC0RA_0LG0RD_1RE---_1LB0RA_0LC1LC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_0RG0LD_1LE---_1RB0LA_0RC1RC_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16343_14 : ~halts (TM_from_str "1RB1LF_0LC0RA_0LG0RD_1RE---_1LB0RA_0LC1LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_0RG0LD_1LE---_1RB0LA_0RC1RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
