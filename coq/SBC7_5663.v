(* SBC7_5663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_5663_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5663_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LB_1RE0RG_0RC0RA_0LF1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5663_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LB_1RE1RG_0RC0RA_0LF1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5663_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1RC1RE_---0LB_0RG0RE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB0LD_1LE0RA_1LC0LG_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LB0RD_1RE0LA_1RC0RG_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB0LD_1LE0RC_1LC0LG_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LB0RD_1RE0LC_1RC0RG_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_0LE0RA_1RA1LC_1LD0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_0LE0RA_1RA1LC_1LD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_0LE0RA_1RA1LC_1LD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5663_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_1LE---_1RF1LE_1RF1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LD_0RE1LG_1LF1RC_0LC---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_0RB1LE_0LF0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LA0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LA0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5663_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LA1LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
