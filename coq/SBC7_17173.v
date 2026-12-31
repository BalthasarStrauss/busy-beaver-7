(* SBC7_17173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17173_00 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE0LG_1RC0LF_0LB0RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17173_01 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE1RC_1LG0LF_0LB0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_17173_02 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_03 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG0LA_0LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_04 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG0LA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17173_05 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RB_1LE1RA_0LF1RE_1LA0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_06 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_0RE0LA_0LF---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_07 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_0RE0LA_0RF---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_08 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_1RE0LA_0LD---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_09 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_1RE0LF_1LD0RA_---1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17173_10 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_1RE0LF_1LD1RA_---1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17173_11 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD0RA_0LE0RG_1RF1LC_0RA---_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RD0LA_0RE0LG_1LF1RC_0LA---_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17173_12 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD0RA_0LE0RG_1RF1LC_0RA---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RD0LA_0RE0LG_1LF1RC_0LA---_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17173_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LA_0RE0RB_1RF1LC_0LE0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17173_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LA_0RE0RB_1RF1LC_0LE1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
