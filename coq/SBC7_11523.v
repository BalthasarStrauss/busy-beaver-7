(* SBC7_11523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11523_00 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LG1RD_0LA---_0RF1LB_1RG0RG_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11523_01 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11523_02 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RF1LD_1RE0RF_1RC1LF_0RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11523_03 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RG1LD_0LE1LE_0RF0LB_1LB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LG1RD_0RE1RE_0LF0RB_1RB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11523_04 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RG1LD_1LA0LC_0RF1LF_1RA1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11523_05 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RG1LD_1LA0LC_0RF1RF_1RA1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11523_06 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE1LD_0LC0LG_1RF1LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11523_07 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE1LD_0LC0LG_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11523_08 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE1LD_0LC0LG_1RF1RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11523_09 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE1LD_0LC1RB_1RF1LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11523_10 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE1LD_0LC1RB_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11523_11 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE1LD_0LC1RB_1RF1RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11523_12 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LG1LD_1LE---_1RF0LC_1RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11523_13 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LA1LC_---1RE_0RF0LC_1RA0RG_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11523_14 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LA1LC_---1RE_0RF0LC_1RA0RG_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
