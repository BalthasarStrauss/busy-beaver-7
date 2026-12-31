(* SBC7_19061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19061_00 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LE_0LA---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19061_01 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LE_1LB---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19061_02 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_0LF0LA_0LD---_1LG0RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19061_03 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1RB_---0LE_1LA1LF_0LB0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1LB_---0RE_1RA1RF_0RB0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19061_04 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD1RG_1LE0LD_0LA1LF_---0LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19061_05 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19061_06 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19061_07 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19061_08 : ~halts (TM_from_str "1RB0RE_1RC0RC_0RD0LE_1LB1LG_0LG1LF_1RA1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19061_09 : ~halts (TM_from_str "1RB0RE_1RC0RC_0RD0LF_1LE0RA_1LA0LA_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19061_10 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19061_11 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19061_12 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19061_13 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19061_14 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RG_1LF1LE_---0LC_1LG1LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LG_1RF1RE_---0RC_1RG1RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
