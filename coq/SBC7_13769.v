(* SBC7_13769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LF_1LD1RB_0RF1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RF_1RD1LB_0LF1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LF_1LD1RB_0RF1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RF_1RD1LB_0LF1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LF_1LD1RB_0RG---_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RF_1RD1LB_0LG---_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LF_1LD1RB_0RG---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RF_1RD1LB_0LG---_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LG_1LD0LF_0RA---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RG_1RD0RF_0LA---_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD0LF_0RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD0RF_0LG---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13769_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD0LF_0RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD0RF_0LG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD1RB_0RF0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD1LB_0LF0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD1RB_0RF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD1LB_0LF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD1RB_0RG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD1LB_0LG---_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD1RB_0RG---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD1LB_0LG---_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LD1RB_0RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RD1LB_0LG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LF_1LG1RB_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RF_1RG1LB_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LG_1LD0LF_0RA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RG_1RD0RF_0LA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13769_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB1LG_1LD0LF_0RA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB1RG_1RD0RF_0LA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
