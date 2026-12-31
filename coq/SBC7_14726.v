(* SBC7_14726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_00 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RD0RD_0RE---_1LF1RA_0LG0RA_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_01 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RD0RD_0RE---_1LF1RA_0LG0RA_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_02 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RD0RD_0RE---_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_03 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RD0RD_0RE---_1LF1RA_0LG0RC_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_04 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RF0RD_0RE---_1LF1RA_0LG0RA_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_05 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RF0RD_0RE---_1LF1RA_0LG0RC_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14726_06 : ~halts (TM_from_str "1RB0RD_0LC1LG_0LE0RD_1LB0RG_0LF0RD_1RF0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14726_07 : ~halts (TM_from_str "1RB0RD_0LC1LG_0LE0RD_1LB0RG_0LF1RB_1RF0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14726_08 : ~halts (TM_from_str "1RB0RD_0LC1LG_0LF1LD_0RE0LB_1LA0RC_1RD1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RG_0RF1RD_0LE0RB_1RA0LC_1LD1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14726_09 : ~halts (TM_from_str "1RB0RD_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14726_10 : ~halts (TM_from_str "1RB0RD_0LC1LG_0RF0LD_0LE1LG_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RG_0LF0RD_0RE1RG_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14726_11 : ~halts (TM_from_str "1RB0RD_0LC1LG_1LD0RB_1RE0LF_---0RF_1LC1RA_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RG_1RD0LB_1LE0RF_---0LF_1RC1LA_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14726_12 : ~halts (TM_from_str "1RB0RD_0LC1LG_1LD0RB_1RE0LF_---0RF_1LC1RA_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RG_1RD0LB_1LE0RF_---0LF_1RC1LA_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14726_13 : ~halts (TM_from_str "1RB0RD_0LC1LG_1LD0RB_1RE0LF_---0RF_1LG1RA_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RG_1RD0LB_1LE0RF_---0LF_1RG1LA_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14726_14 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE0LD_1LB1RF_0RB1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
