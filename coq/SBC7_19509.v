(* SBC7_19509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LA_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RA_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LF_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RF_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19509_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19509_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RC1LD_0LE0LF_1RF0LB_0RB---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LC1RD_0RE0RF_1LF0RB_0LB---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19509_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_0RA1LE_1RF0LC_0LE0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_0LA1RE_1LF0RC_0RE0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19509_05 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1LE1RD_1LB1LF_1LE0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1RE1LD_1RB1RF_1RE0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_06 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1LF1LE_1LF0RF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1RF1RE_1RF0LF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_07 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1LF1LE_1LF0RF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1RF1RE_1RF0LF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19509_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LE_1LC1RD_1LF0LF_1LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD1RE_1RC1LD_1RF0RF_1RB1RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LF_---1LE_1LF0LC_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD1RF_---1RE_1RF0RC_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_10 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LF_---1LE_1LF0LC_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD1RF_---1RE_1RF0RC_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19509_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1RB_0LF1RE_0RF0LE_1LB0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_0RE0LE_1LD1LF_0LB0RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_0LE0RE_1RD1RF_0RB0LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19509_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_0RE0LE_1LD1LF_0LB0RD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_0LE0RE_1RD1RF_0RB0LD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19509_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_0RE0LC_---1LF_0LB0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_0LE0RC_---1RF_0RB0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
