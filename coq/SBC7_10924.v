(* SBC7_10924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10924_00 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RE1LD_0LC0RF_0LF0RG_1RG0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10924_01 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RE1LD_0LC1RF_0LF0RG_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_02 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RC_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_03 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RF0LD_0LE1RG_1RC1LB_1LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RC_0LF0RD_0RE1LG_1LC1RB_1RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10924_04 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RG0LD_0LE0RE_1RF1LB_0LA---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RC_0LG0RD_0RE0LE_1LF1RB_0RA---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_05 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RG0LD_1RE1LA_0RF---_1LA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_06 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RG0LD_1RE1LA_0RF---_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_07 : ~halts (TM_from_str "1RB1RC_0LC1LC_1LF0RD_0RE0LC_1LA0RG_1RE1LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10924_08 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10924_09 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RD1LB_0RA0LE_0LD0RF_0RG---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10924_10 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RE1LD_0LC0RF_0RA0LD_0RG0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_11 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RE1LD_0LC0RF_0RA0LG_0RE0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10924_12 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RE1LD_0LC1RF_0RA1LF_---0RG_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10924_13 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RE1LD_0LC1RF_0RA1LF_---0RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10924_14 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RF0LD_0RE0LF_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
