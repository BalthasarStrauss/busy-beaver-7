(* SBC7_14557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_00 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RE_0LE0RA_1RB1RF_0LF0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_01 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RE_0LE0RA_1RB1RF_0LG---_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_02 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RF_0LE0RA_1RB0LB_1RB0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_03 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RF_0RE0RA_0LF1LE_1RB0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_14557_04 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD1RB_0LE1RA_0LF1LD_1LC0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1;0;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14557_05 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD1RB_0LE1RA_0LF1LD_1RB0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14557_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA0RF_0LF0LE_1RB1LC_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RD_1RA0LF_0RF0RE_1LB1RC_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14557_07 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA0RF_0LF0LE_1RB1LC_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RD_1RA0LF_0RF0RE_1LB1RC_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA1RE_0RA0LE_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_09 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA1RE_1RB0LE_0RF0LB_0LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_10 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA1RE_1RB0LE_0RF0LB_0LD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_11 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA1RE_1RD0LE_0RF1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_12 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA1RE_1RD0LE_0RF1LA_0LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_13 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD0RG_0RE1LD_1RC0LF_1LE1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14557_14 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE---_0RG1RF_0LF0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
