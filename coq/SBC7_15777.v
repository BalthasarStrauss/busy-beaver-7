(* SBC7_15777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15777_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LF_0RG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RF_0LG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15777_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA1LG_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA1RG_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15777_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LB0RA_0LE---_1LA0LG_0RB0LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RB0LA_0RE---_1RA0RG_0LB0RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15777_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LB0RA_0LE---_1LA0LG_0RB1LA_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RB0LA_0RE---_1RA0RG_0LB1RA_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15777_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LB0RA_0LE---_1LA0LG_0RB1LA_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RB0LA_0RE---_1RA0RG_0LB1RA_1LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15777_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LB0RA_0LE---_1LA0LG_0RB1LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RB0LA_0RE---_1RA0RG_0LB1RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15777_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LC0RA_0LE---_1LA0LG_0RB0LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RC0LA_0RE---_1RA0RG_0LB0RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15777_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LC0RA_0LE---_1LA0LG_0RB1LA_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RC0LA_0RE---_1RA0RG_0LB1RA_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15777_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LC0RA_0LE---_1LA0LG_0RB1LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RC0LA_0RE---_1RA0RG_0LB1RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15777_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC---_1RB0LF_1LC1RG_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC---_1LB0RF_1RC1LG_0RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15777_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC---_1RB0LF_1LC1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC---_1LB0RF_1RC1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15777_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RD_0LG0LE_1LA0LC_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LD_0RG0RE_1RA0RC_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15777_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RD_0LG0LE_1LA0LC_0RB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LD_0RG0RE_1RA0RC_0LB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15777_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RD_1LG0LE_1LA0LC_0RB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LD_1RG0RE_1RA0RC_0LB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15777_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LG0RD_0LA0LE_1LA0LC_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RG0LD_0RA0RE_1RA0RC_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
