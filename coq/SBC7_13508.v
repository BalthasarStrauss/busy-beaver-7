(* SBC7_13508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13508_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1RB_0LE1RG_---1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13508_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LE_1LE0LB_1LF---_1LB1RF_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD1RE_1RE0RB_1RF---_1RB1LF_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_13508_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RD_1LE1LA_1RF1LD_---0RB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=101110 d1a=- *)
Lemma sbc7_13508_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RC1LE_0LF0RC_0RA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13508_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RE1LE_0LC0RF_0RA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_13508_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RE1LE_0LC1LF_0RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RC1LD_1LE0LC_0LF---_0RB0RD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_07 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LD_1LE1RB_0LF---_0RB0RD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_08 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LD_1LE1RB_1LF---_1RB0RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_1LE0LC_0LF---_0RB0RD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_10 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_1LE0LC_1LF---_1RB0RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_1LE0LC_1LF---_1RB0RD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_12 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD---_1LE0RA_0LF0LB_0RB0RD_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD---_1LE1LE_0LF0LB_0RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13508_14 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD---_1LE1LE_1LF0LB_1RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
