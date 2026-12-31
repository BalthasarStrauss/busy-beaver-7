(* SBC7_19382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19382_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RB_0RE---_1RF0LC_1LB0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LB_0LE---_1LF0RC_1RB0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19382_01 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE0RB_1RD1RA_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_02 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_0LA1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_0RA1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_03 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_0RA1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_0LA1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_04 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_0RC1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_0LC1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_05 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_0RE1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_0LE1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_06 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1LB1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1RB1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_07 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1RC1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1LC1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19382_08 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1RE1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1LE1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19382_09 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RE_1LE0RB_0LC0LF_1RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19382_10 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LE_1LA0LD_1LA0LF_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RE_1RA0RD_1RA0RF_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19382_11 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LF_0RB0LE_---0RB_1LA0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RF_0LB0RE_---0LB_1RA0RG_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19382_12 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LF_0RB1LE_---0LF_1LA0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RF_0LB1RE_---0RF_1RA0RG_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19382_13 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LF_0RB1LE_---0RB_1LA0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RF_0LB1RE_---0LB_1RA0RG_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19382_14 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LG_0LG1LE_0RB0LF_0RD---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RG_0RG1RE_0LB0RF_0LD---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
