(* SBC7_12073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12073_00 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD1LC_1RE0LB_0RA1RG_1RG1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12073_01 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD1LC_1RE1LC_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12073_02 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD1LC_1RE1RG_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12073_03 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LE1RD_0RA0LB_1LD0RD_1RG---_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12073_04 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LF1LD_0LE---_1RF1LB_0RA0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RC_0RF1RD_0RE---_1LF1RB_0LA0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_12073_05 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LF1LD_0LE---_1RF1LB_0RA1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RC_0RF1RD_0RE---_1LF1RB_0LA1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_06 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LG0RD_0RA1RE_0LF---_0RC0LB_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=111011 d1a=1111 *)
Lemma sbc7_12073_07 : ~halts (TM_from_str "1RB1RF_1LC1LC_1LA1LD_1RE0LB_1RA1RE_---0RG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;1;0;1;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12073_08 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LB1RF_0RA0RE_---1RG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_09 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LC0LE_0RA0RA_0RG0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_10 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LC0LE_0RA0RA_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_11 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LC0LE_0RA0RE_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_12 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LC0RE_0RA0LG_0RD1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_13 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LC1LD_0RA0RA_0RG0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12073_14 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LC1LD_0RA0RE_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
