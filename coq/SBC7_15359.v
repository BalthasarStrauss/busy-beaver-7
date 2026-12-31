(* SBC7_15359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15359_00 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RF1RD_1RE0RD_0LA1RC_1RD0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15359_01 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RF1RD_1RE0RD_0LA1RC_1RD0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15359_02 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF0RD_0RE1RD_1LE1LB_0RC---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF0LD_0LE1LD_1RE1RB_0LC---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15359_03 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF0RD_0RE1RD_1LE1LB_0RG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF0LD_0LE1LD_1RE1RB_0LG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15359_04 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF0RD_0RE1RD_1LE1LB_1RC---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF0LD_0LE1LD_1RE1RB_1LC---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15359_05 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF0RD_1RC1LE_1RC0LG_---1LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF0LD_1LC1RE_1LC0RG_---1RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15359_06 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF0RD_1RC1LE_1RC1RA_---1LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF0LD_1LC1RE_1LC1LA_---1RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15359_07 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RA0LD_1RE1LF_0RC0LB_0RE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15359_08 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RA0LD_1RE1LF_0RC0LB_0RE---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15359_09 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RA0LD_1RE1LF_0RC0LB_0RE---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15359_10 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RE0RD_0LD1LB_1RG1RF_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15359_11 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_---0RE_1LB0RG_1LA0LG_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_---0LE_1RB0LG_1RA0RG_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15359_12 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_---1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_---1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15359_13 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_1LB1RE_0LC0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_1RB1LE_0RC0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15359_14 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_1RA0RE_1LD1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_1LA0LE_1RD1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.
