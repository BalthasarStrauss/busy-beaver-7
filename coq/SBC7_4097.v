(* SBC7_4097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4097_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_---0LD_1RA1RE_1RA0RG_0LD1LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_4097_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LD1LA_0RE0LB_1RF0LC_1LD1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0RD1RA_0LE0RB_1LF0RC_1RD1RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4097_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE0LD_1RA0LE_1RF1LC_0RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4097_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE0RD_0RB1LA_1RD1LB_0RD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE0LD_0LB1RA_1LD1RB_0LD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4097_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE1RB_0RB1LA_1RD1LB_0RD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE1LB_0LB1RA_1LD1RB_0LD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4097_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LF1RD_0RG1RE_1LA---_0RA1LG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_4097_06 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LG0LD_1RA1LE_0LF0RA_1LC0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4097_07 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LG0RD_0RE0RE_1RF---_1RC0LC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4097_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LG0RD_0RE1LE_1RF---_1RC0LC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4097_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0LD_0LE---_1LF0RC_0LC0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0RD_0RE---_1RF0LC_0RC0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4097_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0LD_0LE---_1LF0RC_0LC1LG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0RD_0RE---_1RF0LC_0RC1RG_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4097_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0LD_0LE---_1LF1RG_0LC0LB_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0RD_0RE---_1RF1LG_0RC0RB_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4097_12 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0LD_0LE0LG_1LA0RC_0RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0RD_0RE0RG_1RA0LC_0LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4097_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0LD_0LE1LG_1LF0RC_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0RD_0RE1RG_1RF0LC_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4097_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RD0LD_1RE0LA_0RB1LG_0RB0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
