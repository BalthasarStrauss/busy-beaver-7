(* SBC7_13838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_0LE0RC_1LA1RE_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13838_01 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0LG_1LD0RA_0LE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD0LB_1RA0RG_1RD0LA_0RE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_02 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA0RB_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA0RB_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA0RB_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RB_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RB_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RD_0RG1LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RD_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RD_1RG1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RD_1RG1LE_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_11 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RE_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LE0RC_0RF1LE_0RG1LA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_13 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LE0RC_0RF1LE_1RG1LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13838_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LE1LA_0RF1LE_1RG1LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
