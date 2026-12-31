(* SBC7_15600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15600_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15600_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LF_0RE---_1LA1RE_0LG1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RF_0LE---_1RA1LE_0RG1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15600_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LE_1RB1LA_0LB0LF_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RE_1LB1RA_0RB0RF_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1;1;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_15600_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RE_1RA0RG_0RF0LE_0LB---_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15600_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RF_0RE0RB_1RA1LE_0LG0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B D [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15600_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LE_1LE0RB_0LF---_0RA1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RE_1RE0LB_0RF---_0LA1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15600_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LE_1LE0RB_0LF---_0RA1LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RE_1RE0LB_0RF---_0LA1RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15600_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LE_1LE0RB_0LF---_0RA1LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RE_1RE0LB_0RF---_0LA1RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15600_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LE_1LE0RB_0LF---_0RC1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RE_1RE0LB_0RF---_0LC1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15600_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LE_1LE0RB_0LF---_0RC1LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RE_1RE0LB_0RF---_0LC1RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15600_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LF_1RB0RE_1LF0RA_1LG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RF_1LB0LE_1RF0LA_1RG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15600_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD---_1LF0LE_0RA1RC_1RD1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD---_1RF0RE_0LA1LC_1LD1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15600_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD---_1LF0LE_0RA1RF_1RD1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD---_1RF0RE_0LA1LF_1LD1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15600_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD---_1RB1LE_0RG1LF_0LB0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD---_1LB1RE_0LG1RF_0RB0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15600_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD---_1RB1LE_1RB1LF_0LB0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD---_1LB1RE_1LB1RF_0RB0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
