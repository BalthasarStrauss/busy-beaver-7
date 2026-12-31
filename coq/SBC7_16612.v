(* SBC7_16612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16612_00 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RC_1LE0RB_1RE0LF_1LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16612_01 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RG_1LE0RB_1RE0LF_1LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16612_02 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16612_03 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB1RE_1RA0LC_0RF---_1RA0LG_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16612_04 : ~halts (TM_from_str "1RB1RA_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16612_05 : ~halts (TM_from_str "1RB1RA_1RC1LG_1RD0LD_0RE1RF_1LF1LG_0LC---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16612_06 : ~halts (TM_from_str "1RB1RA_1RC1LG_1RD0LD_0RE1RF_1LF1RA_0LC---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16612_07 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16612_08 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0RB_1LA0LE_1LF1LC_---0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD0LB_1RA0RE_1RF1RC_---0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16612_09 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LB0RC_1RE---_1LF0RB_1RF0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16612_10 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LB1RC_1RE---_1LF0RB_1RF0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16612_11 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB1RF_---0LE_0LA1LE_0RA0RG_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16612_12 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0LD_1LC1RA_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16612_13 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0LD_1LC1RA_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16612_14 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LE_0LC---_0RA1RF_1RA0LG_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
