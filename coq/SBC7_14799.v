(* SBC7_14799.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14799) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14799_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LF0RB_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14799_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LF0RC_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_14799_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LF0RF_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A F [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14799_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LF1LF_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14799_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LF1RE_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14799_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LF1RF_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14799_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA---_0RF0LE_1LF---_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14799_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0RG_0LC0LE_1LD0RE_1RD0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0LG_0RC0RE_1RD0LE_1LD0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14799_08 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0LG_0RB1LE_0LC1RF_1RA0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14799_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1LE_1RB0LC_0RD1RG_1RE---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14799_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LE_0LE1RB_0LB1LE_1RG0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14799_11 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1LE_0LC1RB_0LB1LE_1RG0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14799_12 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0LD_0RF1LE_1RF1LB_1RA0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14799_13 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RF_1LB1LE_1LA0LC_0LC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_14799_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_0RD---_0LE0LF_1LA0RA_1LD0RF_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0LD---_0RE0RF_1RA0LA_1RD0LF_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.
