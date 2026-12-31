(* SBC7_13940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13940_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LE_0LA1RA_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13940_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LE_0LA1RA_1LC1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13940_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LE_0LA1RF_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13940_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LE_0LA1RF_1LC1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13940_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0LB_1LF0RA_0LA0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA0RB_1RF0LA_0RA0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13940_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LF_1LA1RB_1LC0LG_0LB0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RF_1RA1LB_1RC0RG_0RB0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13940_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LF_1LE1RB_1LC0LE_0LB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RF_1RE1LB_1RC0RE_0RB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13940_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RA_0LE1LE_0RC1LF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13940_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RA_1LA1RA_1LC1RD_1RG0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13940_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RA_1LC1LE_0RC1LF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13940_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LF_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13940_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LF_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13940_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RB_1RE0LA_0RF0LF_1LC1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13940_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RB_1RE0LA_0RF0LG_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13940_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RB_1RE0LA_0RF1LA_1LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
