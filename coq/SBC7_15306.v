(* SBC7_15306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1001 d1a=- *)
Lemma sbc7_15306_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_---0LD_1LA1LG_1LE0RF_0LG1RF_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LF1LD_0RB---_0RA1LC_0LG1LD_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RF1RD_0LB---_0LA1RC_0RG1RD_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC0LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC0RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1LA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1RA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1LC_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1RC_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_05 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_06 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_07 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15306_08 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1RB_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1LB_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15306_09 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA0LD_1LC0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15306_10 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA1LD_0LB0LF_0RF1LC_1LG0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0LA1RD_0RB0RF_0LF1RC_1RG0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15306_11 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC0LE_1RF0LG_0RB1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC0RE_1LF0RG_0LB1RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15306_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LC_0RA0LF_0LD0RE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RC_0LA0RF_0RD0LE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15306_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD1LB_0RA0LF_---0RA_0LG1LC_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD1RB_0LA0RF_---0LA_0RG1RC_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15306_14 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD1LB_0RA0LF_---0RA_1LG1LC_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD1RB_0LA0RF_---0LA_1RG1RC_0LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
