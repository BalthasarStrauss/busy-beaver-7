(* SBC7_14554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RG_1LA0RB_1LD1RF_0RC---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14554_01 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB0LG_1RC0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14554_02 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB0LG_1RC0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14554_03 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE---_1RC1LA_1RA1LG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_04 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE0LG_1RC0LD_1RA1LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_05 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD0LA_1LE1RF_0LF1RB_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14554_06 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_07 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1RD_1RB1LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1LD_1LB1RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_08 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1RD_1RB1LC_0LG0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1LD_1LB1RC_0RG0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_09 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RE_0LE---_0RG1LA_1LD0RC_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14554_10 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RE_0LE---_0RG1LA_1LD0RF_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14554_11 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_1LE0RE_1RC0LF_1LB0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14554_12 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_1LE0RE_1RC0LF_1LB0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14554_13 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_1LE0RG_---0LF_1LB0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14554_14 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD1LG_1RE1LF_0RF0LA_1LB1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_0RD1RG_1LE1RF_0LF0RA_1RB1LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
