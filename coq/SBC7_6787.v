(* SBC7_6787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6787_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_0LE1LE_1RE0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_0LF1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_02 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_0RA1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6787_03 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_0RA1LE_1RC0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6787_04 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_0RA1LE_1RE0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_0RB1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_1LC1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_1LE1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_1RA1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6787_09 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_1RB1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6787_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0LD_1RA1LE_1LD0LF_0RE0LC_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_---0RD_1LA1RE_1RD0RF_0LE0RC_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_6787_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0RD_1RG1LE_0LF0LB_0LD0LG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6787_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0RD_1RG1LE_0LF0LC_0LD1LB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6787_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0RD_1RG1LE_0LF0LC_0LD1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6787_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0RD_1RG1LE_0LF0LC_0LD1LE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
