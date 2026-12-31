(* SBC7_14357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14357_00 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LC0LD_1RB1LE_0LF0LD_1LD1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_1RC0RD_1LB1RE_0RF0RD_1RD1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14357_01 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD0RD_0LE1RB_0RF1LC_0LA---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD0LD_0RE1LB_0LF1RC_0RA---_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14357_02 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14357_03 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD0RE_0LE0RB_1LG1LF_0LC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD0LE_0RE0LB_1RG1RF_0RC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14357_04 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RA_0RE0RF_1RF1LF_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14357_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RA_0RE1RB_1RF1LF_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14357_06 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RA_0RE1RD_1RF1LF_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14357_07 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RA_0RE1RG_1RF1LF_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14357_08 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RA_1RE0RF_0LC1LF_---0LA_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14357_09 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14357_10 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD---_1LE1RE_0RA1LF_1LA0RB_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_14357_11 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD---_1LE1RE_1RA1LF_1LA0RB_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14357_12 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1LE_0LC---_1RE0LF_1LG0RD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14357_13 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1LE_0LC---_1RE0LF_1LG1RD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14357_14 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0LF_0LE1RA_1RB1LC_0RA---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0RF_0RE1LA_1LB1RC_0LA---_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
