(* SBC7_19145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19145_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_1RA1LD_0LA---_1RG0LA_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19145_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_1RA1LD_0LA---_1RG0LA_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19145_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB0RD_---0RE_0RF1RC_1LG0LF_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19145_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RC1LD_0LE0RA_1RF0LF_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19145_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LA0LD_1LC0LF_1RG0RB_---1LC_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19145_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LA1LD_0RB1LF_1RF0RC_1RG0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19145_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LC0LD_0LE0LG_1RF0LG_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19145_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LC0LD_0LE1LB_1RF0LG_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19145_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LC0LD_0LE1RD_1RF0LG_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19145_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_0LA0LA_1RG---_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_0RA0RA_1LG---_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19145_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_0LA0LA_1RG---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_0RA0RA_1LG---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19145_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_0LA0RF_1RG---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_0RA0LF_1LG---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19145_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_1LF1LF_0LC0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_1RF1RF_0RC0LG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19145_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_1RG0LA_1RA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_1LG0RA_1LA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19145_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_1RG0LA_1RA---_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_1LG0RA_1LA---_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
