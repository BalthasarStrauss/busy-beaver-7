(* SBC7_20350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_00 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RE0LD_1LE---_1LF0LB_1LB0RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_1LE0RD_1RE---_1RF0RB_1RB0LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20350_01 : ~halts (TM_from_str "1RB1RG_0LC0RE_0LD1LB_1RA0RC_1LD0LF_1LD---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20350_02 : ~halts (TM_from_str "1RB1RG_0LC0RE_0LD1LB_1RA0RC_1LD0LF_1LD---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_03 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB0LG_1RF---_1RD0RD_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_04 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB0RA_1RF---_1LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB1LA_1RF---_1LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_06 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LD1RB_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB0LD_1RF---_1LD1RB_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_08 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB1LB_1RF---_1LC1RB_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20350_09 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB1RA_1RF---_1LF0LD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20350_10 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LD1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20350_11 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LD1RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20350_12 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LG1RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20350_13 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD1RC_1RE0LD_0LF0RA_0RD1LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20350_14 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RB0LD_1LC1RD_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
