(* SBC7_11146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11146_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11146_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0LE1LA_1LF0RB_1RE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0RE1RA_1RF0LB_1LE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11146_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0LE1LA_1LF0RB_1RE1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0RE1RA_1RF0LB_1LE1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11146_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0LE1LA_1LF0RB_1RE1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0RE1RA_1RF0LB_1LE1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11146_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0LE1LA_1LF0RB_1RE1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0RE1RA_1RF0LB_1LE1LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11146_05 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0LE1LA_1LF0RB_1RF1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0RE1RA_1RF0LB_1LF1LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11146_06 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LE0LD_0LB0RD_1RE1RF_1RB---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11146_07 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LE0LD_0RC1LB_1LF1RF_1RA---_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11146_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1RD_0LB0RE_1RC0RB_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11146_09 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1RD_0LB0RE_1RC1RF_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_11146_10 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE---_0LF1LE_1LC0LB_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_11146_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE---_0LF1LE_1LC0LF_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_11146_12 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE---_0LF1LE_1LC0RD_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_11146_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE0RE_0LB1RF_1RG---_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11146_14 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE1RD_1RF1LE_0LD0RF_0RA1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
