(* SBC7_4243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4243_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4243_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4243_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RE0RB_0LA1LE_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LE0LB_0RA1RE_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_4243_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LA1RE_1LC0LB_---0LC_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_4243_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LA1RE_1LC0LB_---0LC_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_4243_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LA1RE_1LC1LA_---0LC_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_4243_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LA1RE_1LC1LA_---0LC_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4243_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1RB1LE_0RG1RA_---1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4243_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1RB1LE_1RF1RA_---1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4243_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD---_0LE1RF_0LB1LE_0RA0RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4243_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD---_0LE1RF_0LB1LE_0RA0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4243_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1LE_0RE0LA_1LF0RF_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD1RE_0LE0RA_1RF0LF_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4243_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1RD_1RE---_0LF0RA_1LG1RF_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4243_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1RD_1RE---_0LF0RA_1LG1RF_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4243_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_1LA0RE_1RD1RG_1LA1LF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
