(* SBC7_13207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13207_00 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1LF_1LG1RE_0LC0RA_1RE0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD1RF_1RG1LE_0RC0LA_1LE0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13207_01 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LG1LA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RG1RA_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13207_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LC_1RG0LE_1LC1LF_1LD1LA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RC_1LG0RE_1RC1RF_1RD1RA_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13207_03 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LE_1LA0LG_1LF0RD_0LC1RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1RE_1RA0RG_1RF0LD_0RC1LD_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13207_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LC_1LE1RG_0LB0RC_1LB1LA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13207_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RE1LE_1LG1RB_1RD0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LE1RE_1RG1LB_1LD0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13207_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_0LG1LE_0LF0RF_0LC1RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_0RG1RE_0RF0LF_0RC1LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13207_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0RF0LE_1LF0LD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13207_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_0LE0LF_0LG1LB_0RC1LE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_13207_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RD_1LE0LG_1RB0LF_1LD0RA_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LD_1RE0RG_1LB0RF_1RD0LA_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13207_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LG0LE_1LC1LF_0LD1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_0RG0RE_1RC1RF_0RD1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_13207_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0LE1LE_1LF0RD_0LG0LD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0RE1RE_1RF0LD_0RG0RD_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_13207_12 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LC0RF_1LB1LC_1RB1RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13207_13 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LB_0LE0RD_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RB_0RE0LD_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13207_14 : ~halts (TM_from_str "1RB---_1RC1LE_0LD0RA_1RG0LE_0LF1RF_1LB0RD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0RD0LA_1LG0RE_0RF1LF_1RB0LD_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
