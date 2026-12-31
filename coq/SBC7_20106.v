(* SBC7_20106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RF0LD_0RA1LE_0LC---_0LG0RD_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0LB_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0LB_0RG---_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20106_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RF_0RG0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RF_0RG0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RF_0RG0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RF_0RG0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20106_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RF_1RG0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20106_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RF_1RG0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20106_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_1LC0RE_1LB---_0RC1RG_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20106_10 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE1LD_0RG0LC_1RF1RA_1RC---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_20106_11 : ~halts (TM_from_str "1RB1RC_1LA1RG_0RB1LD_---0LE_0LF1LE_0RB1LA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20106_12 : ~halts (TM_from_str "1RB1RC_1LA1RG_0RB1LD_---0LE_0LF1LE_1LG1LA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_20106_13 : ~halts (TM_from_str "1RB1RC_1LA1RG_0RB1LD_---0LE_0LF1LE_1RA1LA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_20106_14 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LF0LD_---0RE_1LC1RB_0LB0LC_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1RF0RD_---0LE_1RC1LB_0RB0RC_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
