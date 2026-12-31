(* SBC7_19575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19575_00 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD0RE_1LB1LG_1LF0LA_1RB---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD0LE_1RB1RG_1RF0RA_1LB---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19575_01 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD0RE_1LB1LG_1LF0LF_1RB---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD0LE_1RB1RG_1RF0RF_1LB---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19575_02 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RE_1LB1LF_1LA0RC_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD1LE_1RB1RF_1RA0LC_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19575_03 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RE_1LB1LF_1LA0RC_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD1LE_1RB1RF_1RA0LC_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19575_04 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RE_1LB1LF_1LA0RC_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD1LE_1RB1RF_1RA0LC_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19575_05 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RE_1LB1LF_1LA0RC_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD1LE_1RB1RF_1RA0LC_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19575_06 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RE_1LB1LF_1LA0RC_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD1LE_1RB1RF_1RA0LC_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19575_07 : ~halts (TM_from_str "1RB1LD_0RC1LA_1RD1RA_0LA1RE_1RG0RF_0LD0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19575_08 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RF_0LE0LG_1LA0LC_1RC1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LF_0RE0RG_1RA0RC_1LC1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19575_09 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LG_0RF0LB_1RC0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19575_10 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD0LF_1LE0RG_1LC1LF_0LA---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD0RF_1RE0LG_1RC1RF_0RA---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19575_11 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_0RG0RB_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19575_12 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_0RG0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19575_13 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_0RG0RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19575_14 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_1RG0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
