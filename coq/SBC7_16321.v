(* SBC7_16321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16321_00 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_0LA1LA_0LC0LG_0RD---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_0RA1RA_0RC0RG_0LD---_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16321_01 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_0LA1LA_0LC0LG_1RB---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_0RA1RA_0RC0RG_1LB---_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16321_02 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_0LF1LA_0LC0LG_1RB---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_0RF1RA_0RC0RG_1LB---_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16321_03 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LA_1LC1RB_---1LF_1LG0LD_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16321_04 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LA_1LC1RB_---1LF_1LG1RC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16321_05 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RD_0RA1LE_1LG0LF_0RA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD0LD_0LA1RE_1RG0RF_0LA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16321_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RD_0RA1LE_1LG0LF_0RC---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD0LD_0LA1RE_1RG0RF_0LC---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16321_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RD_0RD1LE_1LG0LF_0RA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD0LD_0LD1RE_1RG0RF_0LA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_16321_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RF_0RA0LA_0LF0RC_0RG1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=110110 d1a=11 *)
Lemma sbc7_16321_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RF_1RA0LA_0LF0RC_0RG1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16321_10 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD---_0LE0LD_1RF0RA_1LA0LG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_0LD---_0RE0RD_1LF0LA_1RA0RG_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_16321_11 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD0RE_1LA0RG_1LF1RC_0LA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [1] [0;1;1] [1] [0;1;0;0;0;1] [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_16321_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD0RE_1LB0RG_1LF1RC_0LA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [1] [0;1;1] [1] [0;1;0;0;0;1] [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16321_13 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16321_14 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RB1RG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
