(* SBC7_12956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12956_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_1RE1RC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_1LE1LC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12956_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0LF0LA_0LD0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0RF0RA_0RD0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12956_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RA_0LF0LC_0LB0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LA_0RF0RC_0RB0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12956_03 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RA_0LF0LC_0LB0RE_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LA_0RF0RC_0RB0LE_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12956_04 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1RC1LB_0LF0LA_0LB0RE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1LC1RB_0RF0RA_0RB0LE_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12956_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RD_0RB0LA_1LF0RE_0LA1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LD_0LB0RA_1RF0LE_0RA1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12956_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RD_0RB0LA_1LF1LB_0LA1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LD_0LB0RA_1RF1RB_0RA1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_12956_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_1LB1LF_1LF0LD_1RB0LA_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_1RB1RF_1RF0RD_1LB0RA_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12956_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LE_0LF0LA_0RG0LB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RE_0RF0RA_0LG0RB_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12956_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LE_0LF0LA_0RG0LB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RE_0RF0RA_0LG0RB_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12956_10 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LG_0LF0RD_0RG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RG_0RF0LD_0LG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12956_11 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1RB1RE_---0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12956_12 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RD_0LF0RD_0LG0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12956_13 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LB1LE_0LF0LA_1LD0RE_1LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_1RB1RE_0RF0RA_1RD0LE_1RG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12956_14 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1LA_0RE0LF_1LF0RF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
