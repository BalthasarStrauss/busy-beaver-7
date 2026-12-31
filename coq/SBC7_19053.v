(* SBC7_19053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19053_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_1LE1LG_1RF0LA_1LC1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_1RE1RG_1LF0RA_1RC1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19053_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LE1RB_0LF1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19053_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19053_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1RD_1LD0LC_0LF1RD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19053_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB1LF_1LD0RB_0LG1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB1RF_1RD0LB_0RG1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19053_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LE0RB_0LF0LD_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19053_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_1RB1LD_0RA0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19053_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_0RB---_0RD0RG_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19053_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LB---_0RB1LF_0RA0LG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19053_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1RD_1RB1LE_0RA0LF_0LG1LB_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19053_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1RD_1RD1LE_0RA0LF_0LG1LB_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19053_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1LE0LA_1LF1LF_0RB---_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1RE0RA_1RF1RF_0LB---_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19053_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1LE0LA_1LF1LG_0RE---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1RE0RA_1RF1RG_0LE---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19053_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1LE0LA_1LF1RB_0RB---_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1RE0RA_1RF1LB_0LB---_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19053_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1LE0LA_1LF1RB_0RB---_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1RE0RA_1RF1LB_0LB---_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
