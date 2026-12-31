(* SBC7_17665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17665_00 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_---0RB_1LG1LF_0LE0LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_---0LB_1RG1RF_0RE0RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17665_01 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0LD_1LE1LF_1RB0RA_1LA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_---0RD_1RE1RF_1LB0LA_1RA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17665_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA0LD_1LA1RC_0LC1LF_1RF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA0RD_1RA1LC_0RC1RF_1LF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17665_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LD_1LA1LG_1RF0RA_1LC1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RD_1RA1RG_1LF0LA_1RC1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17665_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LE---_1LA0LG_0LG1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RE---_1RA0RG_0RG1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17665_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LE1LG_0LC1LC_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RE1RG_0RC1RC_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17665_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RA_1LA0RG_1LF1LB_1RC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LA_1RA0LG_1RF1RB_1LC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17665_07 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RC_1LA0RC_1LF1LD_---0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD1LC_1RA0LC_1RF1RD_---0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17665_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1LE1LA_0LB0LD_1LD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1RE1RA_0RB0RD_1RD1LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17665_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17665_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_0RA1LA_0LF0LC_1LA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RG_0LA1RA_0RF0RC_1RA0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17665_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LE_1LA1LE_1RG0LC_---0RA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RE_1RA1RE_1LG0RC_---0LA_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_17665_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LF_1LA1RB_1LF1LC_0LA0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RF_1RA1LB_1RF1RC_0RA0LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [1] [1] [1] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17665_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0LF_1LD1LD_0LA0LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA0RF_1RD1RD_0RA0RB_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17665_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1LD_1LA1RD_1LF1RC_---0LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1RD_1RA1LD_1RF1LC_---0RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
