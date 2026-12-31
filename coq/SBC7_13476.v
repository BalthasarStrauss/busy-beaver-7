(* SBC7_13476.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13476) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RG_1LE0LB_1LB---_1RG1LF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LG_1RE0RB_1RB---_1LG1RF_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13476_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LB_1RE---_0RB1LC_1RG0LB_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13476_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LB_1RE---_0RB1LC_1RG1RA_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LE_1LE0RG_1RB0LG_0LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LE_1LE0RG_1RB0LG_0LE1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_13476_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LG_1LE---_1LF1LE_1RA0RB_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD1LF_1LE0RG_1RB0LG_0LE0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD1RF_1RE0LG_1LB0RG_0RE0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13476_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LG_0RA0RB_0RD0LB_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13476_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LG_0RA0RB_0RD0LB_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13476_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LG_0RA0RC_0RD0LB_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB0LG_0LG1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB0RG_0RG1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13476_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB0LG_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB0RG_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB0RE_0LG1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB0LE_0RG1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13476_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1LA_0LG1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1RA_0RG1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13476_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1LA_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1RA_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
