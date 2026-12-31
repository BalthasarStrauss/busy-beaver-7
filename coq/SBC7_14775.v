(* SBC7_14775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14775_00 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD1RA_1RE0LF_0RB1RG_0RB1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14775_01 : ~halts (TM_from_str "1RB0RD_1LC1RD_0RA0LD_0LE1RG_1LF0RC_0LC0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_0LA0RD_0RE1LG_1RF0LC_0RC0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14775_02 : ~halts (TM_from_str "1RB0RD_1LC1RD_0RD1RA_1RE1LF_0RB0RF_0LD0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14775_03 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RF0RE_1RB---_0RG0LB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14775_04 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14775_05 : ~halts (TM_from_str "1RB0RD_1LC1RD_1RA0LB_1LE1RG_1LF0LB_---1RB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_14775_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_0LF1RD_1LD1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RF_0RF1LD_1RD1RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_14775_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_1LE1RD_1LD1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RF_1RE1LD_1RD1RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14775_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0LD_0RB---_1RF0LF_0RB1LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14775_09 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0LD_0RB1LG_1RD1RF_0LC---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14775_10 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0LD_0RB1RG_1RF0LF_0RB1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14775_11 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0RA_0RB---_1RF0LF_0RB1LG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14775_12 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0RA_0RB---_1RF0LF_0RG1LC_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14775_13 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0RA_0RB---_1RF0LG_0RB1LC_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14775_14 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0RA_0RB0LG_1RD0LF_0RB1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
