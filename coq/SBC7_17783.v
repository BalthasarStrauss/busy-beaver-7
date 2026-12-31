(* SBC7_17783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17783_00 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LF_1LF1RA_1LG0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RF_1RF1LA_1RG0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17783_01 : ~halts (TM_from_str "1RB0LE_0LC0LC_1LE1RD_0RC1LB_0LF0RC_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RC_1RE1LD_0LC1RB_0RF0LC_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17783_02 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LG_1LF---_1RC1LA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RG_1RF---_1LC1RA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17783_03 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_1LF1LD_0RB---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_1RF1RD_0LB---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17783_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB0RC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB0LC_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17783_05 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LD_1LE0RF_0LF1LC_1LA1RC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RD_1RE0LF_0RF1RC_1RA1LC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_17783_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF1LG_1LA1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF1RG_1RA1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17783_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LD1LA_1RE1LF_0RB0LG_0LA0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RD1RA_1LE1RF_0LB0RG_0RA0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17783_08 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1LE0RC_1LF0LG_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RA_1RE0LC_1RF0RG_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17783_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1LE0RC_1LF0LG_1LA1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RA_1RE0LC_1RF0RG_1RA1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17783_10 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1LE0RC_1LF1LG_1LA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RA_1RE0LC_1RF1RG_1RA1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17783_11 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LC_1LE0RC_1LF1LG_1LA1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RC_1RE0LC_1RF1RG_1RA1RF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17783_12 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LG1LD_0RB---_1RF1LB_1LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RG1RD_0LB---_1LF1RB_1RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17783_13 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA1LD_0LE---_1LF1RG_1LA0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RA1RD_0RE---_1RF1LG_1RA0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17783_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
