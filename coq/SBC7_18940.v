(* SBC7_18940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18940_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RG_0LF0RD_1RF0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18940_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RG_1LF0RD_1RD---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18940_02 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LF1RD_1LE---_0RG0LB_1RG0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [0] [0] [0] [0] [1;0] [1;1] [0;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18940_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RD1LC_1RF0LE_1LB0RD_0RE1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_18940_04 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_1RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18940_05 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RB_1RF0LG_---1RA_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18940_06 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RB_1RF0LG_---1RA_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_07 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LG---_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_08 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE0RG_1LB1RF_1RD0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_09 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE0RG_1LB1RF_1RD0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_10 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE0RG_1LB1RF_1RD1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_11 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE1RF_1LB1RC_0LG---_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_12 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE1RG_1LF1RC_0LC1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_13 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE1RG_1LF1RC_0RF1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18940_14 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE0LD_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
