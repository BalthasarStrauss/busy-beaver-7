(* SBC7_18901.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18901) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_00 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE0RA_1RC0LC_1RG1RE_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_01 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE0RA_1RC0LG_1RD1RE_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_02 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE0RA_1RC0LG_1RD1RE_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_03 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE1LE_1RC0LC_1RG1RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_04 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE1LE_1RC0LC_1RG1RE_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18901_05 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_0LE1RG_1RD0LF_1LE1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18901_06 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LD1LC_1RD1RE_0RB0RF_0RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_07 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LE0LD_0RE---_1RF1LG_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_08 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LF1RD_0RE0LB_1LC1LG_0RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0RF1LD_0LE0RB_1RC1RG_0LB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_09 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LF1RD_0RE0LB_1LC1LG_1RD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0RF1LD_0LE0RB_1RC1RG_1LD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_10 : ~halts (TM_from_str "1RB0RC_1LA0LC_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_11 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LD_0LE0RG_1RF0LF_1RB1LD_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_12 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RG0LB_0LF0LE_0RF---_1RC1LG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0LG0RB_0RF0RE_0LF---_1LC1RG_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_13 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LD0RD_0LE0LG_1RF1LC_0RC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18901_14 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RB1LD_0LE0RF_1RC0LC_1RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
