(* SBC7_19252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19252_00 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RF0LD_1LE1LF_0LC0LE_0RA---_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LF0RD_1RE1RF_0RC0RE_0LA---_0LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19252_01 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD0LC_1RB0LC_1RA1RF_0LD0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19252_02 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_1RA0LB_0RE1RF_1LD0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19252_03 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_1RA0LE_1LC1RF_1LD0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19252_04 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RB0LD_1LC0LB_1RA1RF_0LC0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19252_05 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA1LD_0LE1LD_1RF0LB_1RA---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA1RD_0RE1RD_1LF0RB_1LA---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19252_06 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA1RD_0LE1LD_1RF0LB_1RA---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA1LD_0RE1RD_1LF0RB_1LA---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19252_07 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LE0LD_0RC---_1LA1RF_0RA1RA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19252_08 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LF0LD_0LE0LB_1RA---_1RC0RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RF0RD_0RE0RB_1LA---_1LC0LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_19252_09 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LF0LD_1RE0RB_0RD1LA_0LE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RF0RD_1LE0LB_0LD1RA_0RE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A C [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110111 d1a=11 *)
Lemma sbc7_19252_10 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LG0LD_1RE---_1RB1RA_0LB1LB_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RG0RD_1LE---_1LB1LA_0RB1RB_0LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [0] [1] [0;1;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19252_11 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD0LC_0RE1LG_0LB1RA_---1LE_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_19252_12 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD1LB_1RB0RE_1RA1RF_1RG0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LD1RB_1LB0LE_1LA1LF_1LG0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19252_13 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RE0LD_1LC0LE_0LA0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19252_14 : ~halts (TM_from_str "1RB0RG_1LC1LG_---0LD_0RD1RE_1LF0LB_0LG1LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RG_---0RD_0LD1LE_1RF0RB_0RG1RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
