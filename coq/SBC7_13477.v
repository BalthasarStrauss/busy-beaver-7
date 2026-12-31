(* SBC7_13477.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13477) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13477_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1LB_0LG1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1RB_0RG1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13477_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1LB_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1RB_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13477_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1LF_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1RF_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13477_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1RB_0LG1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1LB_0RG1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13477_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_0LB0RF_0RG1LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_0RB0LF_0LG1RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13477_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_0RE1RB_0RD0LB_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13477_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_0RE1RB_0RD0LB_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13477_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_0RE1RB_0RD0LB_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_13477_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RD_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LD_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13477_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RF_0RG0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LF_0LG0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13477_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RG_1RB0RF_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LG_1LB0LF_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13477_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LG_0LB0RF_0RG1LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RG_0RB0LF_0LG1RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13477_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1RE0LF_0LB1LF_0LG1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1LE0RF_0RB1RF_0RG1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13477_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1RE0LF_0LB1LF_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1LE0RF_0RB1RF_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13477_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LF_0LE0LB_1LF---_1RG1LA_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RF_0RE0RB_1RF---_1LG1RA_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
