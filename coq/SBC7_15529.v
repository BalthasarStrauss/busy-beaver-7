(* SBC7_15529.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15529) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15529_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE1LD_1LF0LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE1RD_1RF0RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15529_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE1LD_1LF0LF_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE1RD_1RF0RF_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15529_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1RF_1RE0LG_1LE0LA_0RC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1LF_1LE0RG_1RE0RA_0LC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15529_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1RG_0RE0LF_1LF0RB_0LA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1LG_0LE0RF_1RF0LB_0RA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_15529_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1RG_1LE1LE_0LA0RB_0RD---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15529_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_0RA---_0LG0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_0LA---_0RG0LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15529_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_0RA---_0LG0RF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_0LA---_0RG0LF_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15529_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_0RA---_0LG1LA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_0LA---_0RG1RA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15529_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_0RA---_0LG1RF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_0LA---_0RG1LF_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15529_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_0RA---_0LG1RF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_0LA---_0RG1LF_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15529_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_1RF---_0LG0LE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_1LF---_0RG0RE_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15529_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LD_1RF---_0LG1LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RD_1LF---_0RG1RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15529_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LF_0RA---_0LG0RF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RF_0LA---_0RG0LF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15529_13 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0RG_1RF---_0LF0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0LG_1LF---_0RF0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15529_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA1RD_1RF0LG_0LF0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA1LD_1LF0RG_0RF0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
