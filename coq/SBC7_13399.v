(* SBC7_13399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0LG_1RF---_1LD0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_01 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0RF_1RD0LF_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_02 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0RF_1RD0RG_0RB0LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_03 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0RF_1RD1RG_0RB0LC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_04 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0RF_1RD1RG_0RB0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_05 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0RF_1RD1RG_0RB0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_06 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE1LB_1RF---_1LC0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_07 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_0RA0RF_1RD---_1RG0RB_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_08 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_0RA0RF_1RD---_1RG0RB_1RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13399_09 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA1RG_1LF---_1RD0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13399_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RC1LD_1RB0LE_1LF0RA_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1LC1RD_1LB0RE_1RF0LA_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13399_11 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RC1LD_1RB0LE_1LF0RA_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1LC1RD_1LB0RE_1RF0LA_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13399_12 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RC1LD_1RB0LE_1LF0RA_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1LC1RD_1LB0RE_1RF0LA_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13399_13 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RE1LD_0LC1RA_0RF---_1LB1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13399_14 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RA1RD_0RE0LB_1LF1RG_0LG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.
