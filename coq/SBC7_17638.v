(* SBC7_17638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17638_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_0LA1LE_1LB1LF_0LC0RB_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_0RA1RE_1RB1RF_0RC0LB_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17638_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LC_1LE0RG_0LB0LG_0LC1LD_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RC_1RE0LG_0RB0RG_0RC1RD_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17638_02 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RD_1LE0RG_1LB0LE_0LA1LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LD_1RE0LG_1RB0RE_0RA1RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17638_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_0LE1RA_1LG1LF_1LB0LE_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_0RE1LA_1RG1RF_1RB0RE_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17638_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_0LA0RE_0LB1RF_1LB1RC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_0RA0LE_0RB1LF_1RB1LC_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17638_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RE_1LB0LD_0LF0RA_0LD0RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LE_1RB0RD_0RF0LA_0RD0LA_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17638_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1RE1LE_1LF0LB_0LB1LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1LE1RE_1RF0RB_0RB1RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17638_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LF0LE_1LF0RC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RF0RE_1RF0LC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17638_08 : ~halts (TM_from_str "1RB---_1RC0RD_0LB0RE_1LE1RA_0LF1LB_1LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RB0LE_1RE1LA_0RF1RB_1RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17638_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LA_1RF0LE_1LG1LC_0LC0RB_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RA_1LF0RE_1RG1RC_0RC0LB_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17638_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LF_1RG0LE_1LC1LF_1LD1LA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RF_1LG0RE_1RC1RF_1RD1RA_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17638_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LC1LD_1RF0LE_0LB1LG_1LE1RB_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RC1RD_1LF0RE_0RB1RG_1RE1LB_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17638_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RE1LE_1LG1RB_0RG0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LE1RE_1RG1LB_0LG0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17638_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LD_1LC0LE_1LF1LA_1RD1LC_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RD_1RC0RE_1RF1RA_1LD1RC_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17638_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_1LE1LD_1LB0LF_0LD0RF_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_1RE1RD_1RB0RF_0RD0LF_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
