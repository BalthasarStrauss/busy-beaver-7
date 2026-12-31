(* SBC7_19140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19140_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LA_1RF0LG_0RA0LB_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19140_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LA_1RF0LG_0RA0LB_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19140_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LB_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19140_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LB_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19140_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LB_1RF0LG_0RA0LD_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19140_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LB_1RF0LG_0RA0LD_1RG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19140_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LC_1RF1RG_0RA1LG_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19140_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LF_1RA0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_---0RD_0RE1RF_1LA0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19140_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LF_1RF0LG_0RA1LA_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19140_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LF_1RF0LG_0RA1RE_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19140_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LF_1RF0LG_0RA1RE_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19140_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1RB_1RF1LG_0RA0LC_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19140_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1RD_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19140_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1RD_1RF0LG_0RA1RA_0LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110001 d1=110101 d1a=- *)
Lemma sbc7_19140_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1RF_1RF0LG_0RA0RG_1LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [1;1;0;0;0;1] [1;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.
