(* SBC7_17627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0RG_1LB1LC_0LA0RD_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0LG_1RB1RC_0RA0LD_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0RG_1LB1LC_1LA1RB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0LG_1RB1RC_1RA1LB_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE1RG_1LB1LC_0LA0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE1LG_1RB1RC_0RA0LF_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17627_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_1LE0RG_0LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_1RE0LG_0RA1RF_0RG0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1LB1LC_0LA0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1RB1RC_0RA0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17627_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LB_1LE1RB_1LG1LF_0LB0RD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RB_1RE1LB_1RG1RF_0RB0LD_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_06 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LA_1LE0RC_0RA0LF_1LB0LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RA_1RE0LC_0LA0RF_1RB0RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1LE0RC_0LF0LF_1LB1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LA_1RE0LC_0RF0RF_1RB1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17627_08 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_1LE1RB_1LA0LF_1LC0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1LD1RG_1RE1LB_1RA0RF_1RC0RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17627_09 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LA_1LE1RB_1LF0LF_1LG1LE_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RA_1RE1LB_1RF0RF_1RG1RE_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17627_10 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RA_1LE0LG_1RD0LF_1LD1LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LA_1RE0RG_1LD0RF_1RD1RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17627_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF0LC_1LE1RB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF0RC_1RE1LB_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17627_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF0LC_1RB0LE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF0RC_1LB0RE_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_17627_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LF_1LE0LG_1LA1LC_1LG1RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RF_1RE0RG_1RA1RC_1RG1LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B C [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17627_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LC_1LE1LA_1RG0LF_0LB1RC_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RC_1RE1RA_1LG0RF_0RB1LC_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
