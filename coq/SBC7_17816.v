(* SBC7_17816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17816_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LD_1LE0LG_1LF0RC_0LG0LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RD_1RE0RG_1RF0LC_0RG0RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17816_01 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LE_1LE0RG_0LF1RE_1LA1LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RE_1RE0LG_0RF1LE_1RA1RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17816_02 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LF_1LE0RG_0LF1RE_1LA1LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RF_1RE0LG_0RF1LE_1RA1RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17816_03 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LA_1LE0RG_0LF0LC_1LG1RG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD1RA_1RE0LG_0RF0RC_1RG1LG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17816_04 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RA_1LE1RD_1LG1LF_0LC0LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LA_1RE1LD_1RG1RF_0RC0RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17816_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RA_1LE1RD_1LG1LF_0LC0LE_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LA_1RE1LD_1RG1RF_0RC0RE_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17816_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0RD0LE_1RB0LF_1LE0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0LD0RE_1LB0RF_1RE0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17816_07 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_0LA0LF_0LG0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_0RA0RF_0RG0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17816_08 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_1LE0LD_1LF0LG_1RC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LG_1RE0RD_1RF0RG_1LC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17816_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RE_0LB0LA_1LC1LE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LE_0RB0RA_1RC1RE_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17816_10 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1LB0LD_0RB1RF_0LG0LC_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LE_1RB0RD_0LB1LF_0RG0RC_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17816_11 : ~halts (TM_from_str "1RB0LA_0LB0LC_1LA0RD_1RE1LE_0LF0RF_1RA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0RC_1RA0LD_1LE1RE_0RF0LF_1LA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17816_12 : ~halts (TM_from_str "1RB0LA_0LC1RF_0RF1LD_0LE0LG_0RF0LF_1LA0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_0LF1RD_0RE0RG_0LF0RF_1RA0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17816_13 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_0RD0LF_1LG1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_0LD0RF_1RG1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17816_14 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_0LE---_0LA1LF_1LB1LG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_0RE---_0RA1RF_1RB1RG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
