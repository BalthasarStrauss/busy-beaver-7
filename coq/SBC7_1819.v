(* SBC7_1819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_00 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RG1LD_0LE1RE_1RF0LB_1LA0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LG1RD_0RE1LE_1LF0RB_1RA0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_01 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RG1LD_0LE1RE_1RF0LB_1LA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LG1RD_0RE1LE_1LF0RB_1RA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1819_02 : ~halts (TM_from_str "1RB0LC_0LC0RD_0LE1LA_1LE0RA_1RF0LG_1LC1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0RE1RA_1RE0LA_1LF0RG_1RC1LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1819_03 : ~halts (TM_from_str "1RB0LC_0LC0RD_0LE1LA_1LE0RA_1RF1LG_1LC1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0RE1RA_1RE0LA_1LF1RG_1RC1LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1819_04 : ~halts (TM_from_str "1RB0LC_0LC0RD_0LF0RD_1RE1LB_1LF0RD_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0RF0LD_1LE1RB_1RF0LD_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_05 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE0LC_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1819_06 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE0LF_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_07 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LA0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_08 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LA0RF_1RD0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_09 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LA0RF_1RD1RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_10 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LC0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_11 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LC0RF_1RD0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_12 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LC0RF_1RD1RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1819_13 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LF0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1819_14 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1RA_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
