(* SBC7_14332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14332_00 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LB0RB_1RE1RB_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RE1RD_1RB0LB_1LE1LB_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14332_01 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LF0RD_0RE---_1LB1RA_0RE0LG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14332_02 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LF1LD_1RE1LG_1RA0RF_1RE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RF1RD_1LE1RG_1LA0LF_1LE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14332_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RA1LD_0LE0RB_1LB0RG_0RD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14332_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD1LB_0RE0RG_1RA1RC_---1LA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14332_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD---_0LD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD---_0RD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14332_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD---_0LG0LA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD---_0RG0RA_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14332_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD0RB_0LE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD0LB_0RE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14332_08 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD1LE_0LE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD1RE_0RE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14332_09 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC0LF_0RD1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC0RF_0LD1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14332_10 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC0LF_0RD1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC0RF_0LD1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14332_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC1LB_0RD1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC1RB_0LD1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14332_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC1LB_0RD1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC1RB_0LD1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14332_13 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC1LF_0RD1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC1RF_0LD1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14332_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC1LF_0RD1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC1RF_0LD1RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.
