(* SBC7_17510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17510_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_0RA1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_0LA1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17510_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_1RA1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_1LA1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17510_02 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RG_1LB1LF_0LD1LD_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0RD1LG_1RB1RF_0RD1RD_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17510_03 : ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_0RA1LG_0LD1LF_1RC0LF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RC0RD_0LA1RG_0RD1RF_1LC0RF_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17510_04 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RA_1RB0LF_1LF1RE_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LA_1LB0RF_1RF1LE_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17510_05 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RE_1LD1LE_0LF0LA_1RB0LG_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LE_1RD1RE_0RF0RA_1LB0RG_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17510_06 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RB_0LE0LG_0RF1LF_1LB0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LB_0RE0RG_0LF1RF_1RB0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17510_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0LA_0RA0LF_1LB1LD_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LE_0RE0RA_0LA0RF_1RB1RD_0RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17510_08 : ~halts (TM_from_str "1RB---_1LB0RC_0RE1RD_1RE0RB_1LF0LC_0LA1LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0LE1LD_1LE0LB_1RF0RC_0RA1RG_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17510_09 : ~halts (TM_from_str "1RB---_1LB0RC_1RA1LD_0LE0LF_0LF0LG_0RC0LE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LA1RD_0RE0RF_0RF0RG_0LC0RE_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17510_10 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1LD_0LG0LE_0LF0RA_1LD1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA1RD_0RG0RE_0RF0LA_1RD1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17510_11 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RB_1LE0LA_1LF0LG_0RD0LD_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LB_1RE0RA_1RF0RG_0LD0RD_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17510_12 : ~halts (TM_from_str "1RB---_1LB1RC_1LD0RB_0LE1RD_0LA1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1RD0LB_0RE1LD_0RA1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17510_13 : ~halts (TM_from_str "1RB---_1LB1RC_1LD0RB_1LE1RD_1LG1LF_1LE0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1RD0LB_1RE1LD_1RG1RF_1RE0RE_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17510_14 : ~halts (TM_from_str "1RB---_1LB1RC_1RE1LD_0LF0LC_0RB0RB_---0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LE1RD_0RF0RC_0LB0LB_---0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.
