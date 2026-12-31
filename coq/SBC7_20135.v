(* SBC7_20135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20135_00 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_0RA---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_0LA---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20135_01 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LE1RD_1LE---_1RG0LF_0RE1LB_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_20135_02 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RE1LD_0RE0RA_1RB0LF_1LC1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20135_03 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20135_04 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LD_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20135_05 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20135_06 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20135_07 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LF_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20135_08 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20135_09 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1LF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20135_10 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20135_11 : ~halts (TM_from_str "1RB1RD_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20135_12 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_1RE0RG_1LE0LB_1RA---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20135_13 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_1RE0RG_1LE0LB_1RC---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20135_14 : ~halts (TM_from_str "1RB1RD_0LC1LE_0LF0LD_0RE0RG_1LB0RA_1RF1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
