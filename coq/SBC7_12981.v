(* SBC7_12981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12981_00 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LC0RE_1RC1RG_0RD1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12981_01 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RE0RG_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12981_02 : ~halts (TM_from_str "1RB0LA_0LC---_0LF0LD_0RE1LA_1LC0RG_1RD1LE_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12981_03 : ~halts (TM_from_str "1RB0LA_0LC0LG_0LA1LD_1RE0RG_1RB0RF_1RD---_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12981_04 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RF0RD_0LE---_1LB1RC_0RE1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12981_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0LF_1LF0RG_---1RC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12981_06 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RF1LA_1RE---_1LF0RG_1RE0LA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12981_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE---_1LA0RF_0RB1LC_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12981_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA1LD_1LB0LE_1RF0LG_1LA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA1RD_1RB0RE_1LF0RG_1RA1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12981_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RE0RD_0LE---_1LA0RF_1RG0LA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12981_10 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD0LC_1LE1RB_1LC1RF_---0RD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=100111 d1a=- *)
Lemma sbc7_12981_11 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD1LB_1RE---_1RF0LF_1LA1RG_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12981_12 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG0RD_1LE1RF_0LF1RA_0RB1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12981_13 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG1RD_1LE---_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12981_14 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RD1LA_1RE---_1RG1RF_1RC0RG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
