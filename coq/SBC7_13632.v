(* SBC7_13632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_00 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE0LD_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_01 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1RB_0RB0LA_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_02 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1RB_0RB0LG_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1RG_0RB0LA_0RG---_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_04 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0RD_1RE0LD_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_05 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1LD_1RE0LD_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_06 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RC_1RE0LD_0RB1LA_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13632_07 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RC_1RE0LD_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13632_08 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RD_1RE0LD_0RB1LA_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13632_09 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RD_1RE0LD_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13632_10 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LF0RD_0RE0LD_1LB1RA_0RE0RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13632_11 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LF0RD_0RE1LB_1LB1RA_0RE0RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13632_12 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RF1LD_1LE0RB_0LC0LG_0RD1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LF_1LF1RD_1RE0LB_0RC0RG_0LD1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13632_13 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RF1LD_1LE0RB_0LC1LG_0RD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LF_1LF1RD_1RE0LB_0RC1RG_0LD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13632_14 : ~halts (TM_from_str "1RB0LD_0LC1RG_---0RD_1LE0RG_0LF0RB_1LA0LB_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
