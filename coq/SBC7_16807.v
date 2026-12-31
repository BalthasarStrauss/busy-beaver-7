(* SBC7_16807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_00 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LA0RD_1LA0LF_1LC0RC_0LG1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0RA0LD_1RA0RF_1RC0LC_0RG1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_01 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LF_1LD0RG_---1LB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RF_1RD0LG_---1RB_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_02 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LF_1LD1RF_0LG1LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RF_1RD1LF_0RG1RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_03 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LF_1LD1RG_---1LB_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RF_1RD1LG_---1RB_0LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_04 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LG_1LF0RF_1LA0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RG_1RF0LF_1RA0LD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_05 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LG_1LF0RF_1LA0RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RG_1RF0LF_1RA0LF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_06 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LG_1LF0RF_1LA1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RG_1RF0LF_1RA1LC_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16807_07 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LE---_1RF0LB_1LC1RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RE---_1LF0RB_1RC1LG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_08 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RF0LD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_09 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RF1RD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16807_10 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0LD_0RB1LF_1RF1RB_1LG1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_1RA0RD_0LB1RF_1LF1LB_1RG1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_11 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0LD_0RE0LD_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16807_12 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0RD_0RB1LF_1RC---_0RF0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_13 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16807_14 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
