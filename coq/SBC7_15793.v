(* SBC7_15793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15793_00 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_0LC0RA_0RB0RF_1LG0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15793_01 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_1RA0LC_0RB0RF_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_15793_02 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LD1RG_---0LE_0RE1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15793_03 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LB1RE_0LA1LD_0RF0RG_1RB1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15793_04 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA0RD_1LF0RE_1RC1RD_1LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA0LD_1RF0LE_1LC1LD_1RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15793_05 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB0RF_1RE0LD_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15793_06 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LF0RE_0LC1RG_1RB0LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RF0LE_0RC1LG_1LB0RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15793_07 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LC0RA_0LE1LG_1RG1LF_0LB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RC0LA_0RE1RG_1LG1RF_0RB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15793_08 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0LD_0LE0RA_1RB1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0RD_0RE0LA_1LB1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15793_09 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0LD_0LE0RA_1RB1LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0RD_0RE0LA_1LB1RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15793_10 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0LD_0LE0RA_1RB1LF_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0RD_0RE0LA_1LB1RF_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15793_11 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0RF_1RE0LD_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15793_12 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD1RE_1RG0LE_0RF1LF_0LA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15793_13 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1LF_1LE0RA_0LC0LA_0LG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1RF_1RE0LA_0RC0RA_0RG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15793_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RE_0LF0RC_0RD0RG_0RG1LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
