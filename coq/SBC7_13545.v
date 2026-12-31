(* SBC7_13545.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13545) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13545_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE0LD_0RE1LE_0LF0RA_1RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13545_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RG0LD_0RE1LE_0LF0RA_1RA1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=110 d1a=- *)
Lemma sbc7_13545_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0RA_1LA1LF_1LD1RA_---1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0LA_1RA1RF_1RD1LA_---1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [1;1] [1] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13545_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB0LF_---0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB0RF_---0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13545_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0RD_0RF0LB_1RF1RB_0RB1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_13545_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_0LE0RD_1RC0LF_1LG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13545_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD1RC_1LE1RB_0LF---_0RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13545_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RE1LD_1RE1RB_0RG0LF_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13545_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0LA_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13545_09 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0LA_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13545_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0LD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13545_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0LD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13545_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0RE_1RC1RF_0RG0LD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13545_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0RE_1RC1RF_0RG0LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13545_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LA0RE_1RC1RF_1RG0LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
