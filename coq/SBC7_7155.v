(* SBC7_7155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7155_00 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LA_0RE0RG_1RF1RF_1LA1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7155_01 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_7155_02 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RF_0RF1LE_1RD0LA_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7155_03 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=111 d1a=111 *)
Lemma sbc7_7155_04 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB---_1RE1LD_0RF1RF_1RA1RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7155_05 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB0RA_1RE1LC_0RF---_0RG0RE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7155_06 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB0RD_0RF1LE_1RF1LA_1RG0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_7155_07 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB0RE_1LA1LB_1RF1RE_1RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_7155_08 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB1RG_0RG1LE_1LF0LA_0RE0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7155_09 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LD---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7155_10 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LD0LE_0RF1LC_1RD0LF_1LG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RD_0RD0RE_0LF1RC_1LD0RF_1RG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_7155_11 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LD1LE_0LA1LC_1RF0RE_1RG1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RD_0RD1RE_0RA1RC_1LF0LE_1LG1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7155_12 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RF_0RB0LE_1RA0LC_1RG0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7155_13 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA1RF_0LA0RE_1LD---_0RC0RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7155_14 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA1RG_0RC0RE_1LF0RC_0LA---_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.
