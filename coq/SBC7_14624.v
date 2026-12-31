(* SBC7_14624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14624_00 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LG_0RE0RF_1LF1RC_0LC1RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_01 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LE_0RE0LA_1LF0LB_0LC1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RE_0LE0RA_1RF0RB_0RC1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14624_02 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RD_1LE0RA_1RC0LF_0LG1RD_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14624_03 : ~halts (TM_from_str "1RB0RC_0RC0LA_0LD0RG_1LE0RB_1RC0LF_0RC1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14624_04 : ~halts (TM_from_str "1RB0RC_0RC0LA_1LD0RF_0LE0LG_0RF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RA_1RD0LF_0RE0RG_0LF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14624_05 : ~halts (TM_from_str "1RB0RC_0RC0LA_1LD0RF_0LE0LG_1RB1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RA_1RD0LF_0RE0RG_1LB1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14624_06 : ~halts (TM_from_str "1RB0RC_0RC0LA_1LD0RF_0LE0LG_1RB1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RA_1RD0LF_0RE0RG_1LB1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_07 : ~halts (TM_from_str "1RB0RC_0RC0LB_0LD1RF_1LE0RB_0LA1LB_0RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14624_08 : ~halts (TM_from_str "1RB0RC_0RC0LB_0LD1RG_0LE0LB_1RG1LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RB_0RD1LG_0RE0RB_1LG1RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14624_09 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RE_0LE0RA_0RG0RF_1LA---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_10 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RF_1LE---_1RA1RB_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_11 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_12 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_13 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14624_14 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
