(* SBC7_6727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6727_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1LE0RA_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1RE0LA_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6727_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1LE0RF_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1RE0LF_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6727_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1LE1LE_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1RE1RE_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6727_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0RD_1LG1LE_0LF1RA_1LD0LB_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_---0LD_1RG1RE_0RF1LA_1RD0RB_1LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_6727_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA0LD_0LE1LB_1LA1RG_1RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=111110 d1a=- *)
Lemma sbc7_6727_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA0LD_0RE0LF_0RD0LB_1RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6727_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA0LD_1LE0LB_1LA---_1RA1RF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0000 d1a=1 *)
Lemma sbc7_6727_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1LE0LB_1RB0RA_1RE0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;0;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0000 d1a=1 *)
Lemma sbc7_6727_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1LE0LB_1RB0RA_1RE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;0;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6727_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1LE0LD_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6727_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1LE0LD_1RB0LD_1RA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6727_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1LE0LC_0LF0LB_0RA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1RE0RC_0RF0RB_0LA0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6727_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1LE0LC_0LF0LB_0RA0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1RE0RC_0RF0RB_0LA0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6727_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1LE0LC_0LF0LB_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1RE0RC_0RF0RB_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6727_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1LE0LC_0LF0LB_0RA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1RE0RC_0RF0RB_0LA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
