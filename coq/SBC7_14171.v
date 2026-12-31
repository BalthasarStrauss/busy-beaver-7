(* SBC7_14171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14171_00 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RG_1LE---_0LF1LD_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LG_1RE---_0RF1RD_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14171_01 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RA_1LE0RB_0LA0RD_0RG1RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14171_02 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RA_1LE0RB_0LA0RD_1RG1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14171_03 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RA_1LE0RG_0LA1LC_0RD1RF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14171_04 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RE_0LE0RA_0RG1RF_1LD---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_05 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_06 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14171_08 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LE_1RE0RG_1LA1RA_1LA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14171_09 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RG_1LE---_1LA1LE_1LE0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LC1LA_1RE---_1RC0RG_0LE0RB_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0RC1RA_1LE---_1LC0LG_0RE0LB_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14171_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LC1LA_1RE---_1RC0RG_0LE0RB_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0RC1RA_1LE---_1LC0LG_0RE0LB_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
