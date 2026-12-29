(* SBC7_4806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4806_00 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RB0LD_1LE1RF_1LC0LG_0LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LB0RD_1RE1LF_1RC0RG_0RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4806_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RB0LD_1LE1RF_1LC0LG_0LF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LB0RD_1RE1LF_1RC0RG_0RF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4806_02 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF0LD_1LE1RG_0LF0LF_1LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LF0RD_1RE1LG_0RF0RF_1RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4806_03 : ~halts (TM_from_str "1RB0RA_1LC1LE_---0LD_1RA1LG_0RA1RF_0RG0RD_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4806_04 : ~halts (TM_from_str "1RB0RA_1LC1LE_---0LD_1RA1LG_1RA1RF_0RG0RD_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_4806_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD0LB_1RA1RE_0RG0RF_---0RD_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_4806_06 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LE0LD_1LB1LF_1RC1RA_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_0RE0RD_1RB1RF_1LC1LA_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4806_07 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RE0LD_1RA1LG_---1RF_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4806_08 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LA0LD_0LB0RD_1RF1RE_1RC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4806_09 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LA0LD_0LB1LC_1RF1RE_1RC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4806_10 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_0LE0LF_0RA1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_0RE0RF_0LA1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4806_11 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_1RA0LF_0RA1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_1LA0RF_0LA1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4806_12 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_1RA0LF_1LA1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_1LA0RF_1RA1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4806_13 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_1RA0LF_1LD1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_1LA0RF_1RD1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4806_14 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_1RB0LF_0RA1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_1LB0RF_0LA1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
