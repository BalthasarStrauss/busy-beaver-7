(* SBC7_10611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10611_00 : ~halts (TM_from_str "1RB1RB_0LC0LC_1RE1LD_1LB1RB_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10611_01 : ~halts (TM_from_str "1RB1RB_0LC0LC_1RE1LD_1LB1RB_1RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10611_02 : ~halts (TM_from_str "1RB1RB_0LC0LC_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10611_03 : ~halts (TM_from_str "1RB1RB_0LC0LD_---1RD_1RE0RA_1LF0RA_1LG0LF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RD_---1LD_1LE0LA_1RF0LA_1RG0RF_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10611_04 : ~halts (TM_from_str "1RB1RB_0LC0LD_---1RD_1RE0RA_1LF1LC_1LG0LF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RD_---1LD_1LE0LA_1RF1RC_1RG0RF_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10611_05 : ~halts (TM_from_str "1RB1RB_0LC0LD_0RE1LA_0LA1LB_1LF---_1RG0RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RD_0LE1RA_0RA1RB_1RF---_1LG0LC_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10611_06 : ~halts (TM_from_str "1RB1RB_0LC0LD_1RE1LA_0LA1LB_0RF---_1RG0RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RD_1LE1RA_0RA1RB_0LF---_1LG0LC_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10611_07 : ~halts (TM_from_str "1RB1RB_0LC0LD_1RE1LD_1LB0LF_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10611_08 : ~halts (TM_from_str "1RB1RB_0LC0LD_1RE1LD_1LB1LF_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10611_09 : ~halts (TM_from_str "1RB1RB_0LC0LD_1RE1LD_1LB1RB_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10611_10 : ~halts (TM_from_str "1RB1RB_0LC0LD_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10611_11 : ~halts (TM_from_str "1RB1RB_0LC0LE_1LG0RD_1RE0LC_1LF0RA_1LD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RE_1RG0LD_1LE0RC_1RF0LA_1RD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10611_12 : ~halts (TM_from_str "1RB1RB_0LC0LE_1LG0RD_1RE0LC_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RE_1RG0LD_1LE0RC_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10611_13 : ~halts (TM_from_str "1RB1RB_0LC0LE_1RF1RD_1LA---_0RA1LB_0RG0RF_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10611_14 : ~halts (TM_from_str "1RB1RB_0LC0LF_1LE0RD_1RC1RD_0RA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1RE0LD_1LC1LD_0LA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
