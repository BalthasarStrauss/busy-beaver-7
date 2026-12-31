(* SBC7_17748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17748_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LB1LA_1LE0RE_0LF1LG_1RB0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RB1RA_1RE0LE_0RF1RG_1LB0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17748_01 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_0LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17748_02 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RD_1RB0LF_1LC1LD_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LD_1LB0RF_1RC1RD_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17748_03 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LG_1LE0LB_0RF1LC_1RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RG_1RE0RB_0LF1RC_1LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17748_04 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0LE1RB_1LA1LF_0LG0LD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LD_0RE1LB_1RA1RF_0RG0RD_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_17748_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF0LC_1RB1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF0RC_1LB1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17748_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LF_1LE0LB_0RF1LC_1LD1LA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RF_1RE0RB_0LF1RC_1RD1RA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17748_07 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LA_1LE0LA_1LE0LF_1LG1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RA_1RE0RA_1RE0RF_1RG1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17748_08 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LD_1LE1RB_1LF1LA_1LC0LE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RD_1RE1LB_1RF1RA_1RC0RE_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17748_09 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LD_1LE1RB_1LF1LA_1LC0LE_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RD_1RE1LB_1RF1RA_1RC0RE_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17748_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LD_1LE1RB_1LF1LA_1LC0LE_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RD_1RE1LB_1RF1RA_1RC0RE_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17748_11 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LD_1LE1RB_1LF1LA_1LC0LE_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RD_1RE1LB_1RF1RA_1RC0RE_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17748_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0RF1LC_0LD1RB_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0LF1RC_0RD1LB_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17748_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0RF1LC_0LD1RB_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0LF1RC_0RD1LB_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17748_14 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_0RF0RC_1LG0LA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_0LF0LC_1RG0RA_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.
