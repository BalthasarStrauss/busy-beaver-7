(* SBC7_14564.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14564) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14564_00 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_0LE0RF_1LC1RE_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14564_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_0LE1RF_1LC1RE_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14564_02 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_1LC0RF_1LC1RD_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14564_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_1LC0RF_1LC1RE_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14564_04 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_1LC1RF_1LC1RE_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_05 : ~halts (TM_from_str "1RB0RB_1LA0RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_06 : ~halts (TM_from_str "1RB0RB_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14564_07 : ~halts (TM_from_str "1RB0RB_1LA0RC_1LD1RC_1LE1RB_1LB1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0LC_1RD1LC_1RE1LB_1RB1RF_0RE0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_08 : ~halts (TM_from_str "1RB0RB_1LA0RC_1LD1RE_0LE---_0RF0LG_1LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_09 : ~halts (TM_from_str "1RB0RB_1LA0RC_1RD0RE_1RE0LE_0RF0LG_1LG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14564_10 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0RC_1LE---_1RF0LF_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0LC_1RE---_1LF0RF_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_11 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0RC_1RA1LE_0LF0LA_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0LC_1LA1RE_0RF0RA_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14564_12 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0RC_1RA1LE_0LF0LG_1RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0LC_1LA1RE_0RF0RG_1LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_13 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0RC_1RA1LE_0LF0LG_1RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0LC_1LA1RE_0RF0RG_1LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14564_14 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0RC_1RA1LE_0LF0LG_1RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0LC_1LA1RE_0RF0RG_1LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
