(* SBC7_20353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_00 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1LD_0RB0LD_1LF---_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_01 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1LD_0RB0LD_1LF---_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_20353_02 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LD1LB_1RA0LA_0RF0RE_1LD0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_0RD1RB_1LA0RA_0LF0LE_1RD0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20353_03 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LD1RC_1RF0RE_1LB1RF_1LE1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20353_04 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LD1RC_1RF0RE_1LB1RF_1RA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20353_05 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LD1RC_1RF0RE_1LB1RF_1RA1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_06 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LF1LD_0RB0LB_1LF---_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_07 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LG1LD_0RB0LB_1LF---_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_08 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LG1RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20353_09 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RF1LD_1RE---_1LF0LB_0LD0RA_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_0LF1RD_1LE---_1RF0RB_0RD0LA_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_10 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RA1LD_0RB0LB_1LF---_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_11 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RA1RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20353_12 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RE1LD_1RE---_1LF0LB_0LD0RA_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1LE1RD_1LE---_1RF0RB_0RD0LA_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_13 : ~halts (TM_from_str "1RB1RG_0LC1LF_---1LD_1LE0LB_0RB0RC_1RA0LG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20353_14 : ~halts (TM_from_str "1RB1RG_0LC1LF_---1LD_1RE0LB_0RB1LE_1RA0LG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
