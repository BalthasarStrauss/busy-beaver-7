(* SBC7_14075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14075_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RG_1LB0LA_0RC1LF_0LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14075_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1LA_0LC---_1RA1LF_0LG0RB_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_02 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LA_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RA_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_03 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LA_1LF0RA_1LA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RA_1RF0LA_1RA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LF_1LD0RA_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RF_1RD0LA_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LF_1LD0RA_0LA1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RF_1RD0LA_0RA1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LG_1LD0RF_1RB---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RG_1RD0LF_1LB---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_07 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LG_1LD0RF_1RB---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RG_1RD0LF_1LB---_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14075_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RD_1LA0LG_1LD0RF_1RB---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LD_1RA0RG_1RD0LF_1LB---_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14075_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD---_0RF1RE_1LA0LD_1RG0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14075_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD---_0RF1RE_1LA0LD_1RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14075_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1LD_0LA1RE_1LC1LB_0RG1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD1RD_0RA1LE_1RC1RB_0LG1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14075_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LC_1LE1RG_0LB1RF_1LB0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14075_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RD_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14075_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LE_1LB0LB_0LD1LA_0LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1RE_1RB0RB_0RD1RA_0RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
