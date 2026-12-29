(* SBC7_5203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5203_00 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LD1LA_1RF1LE_1RF0LB_1RA1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5203_01 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE0RD_0LC0RG_1LF1LA_1RC0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5203_02 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE0RD_0LC0RG_1LF1RA_1RC0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5203_03 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE1LA_0LF1LE_1RF0LB_1RA1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5203_04 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE1LA_0RF1LE_1RF0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5203_05 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE1LA_0RF1LE_1RF0LB_1RA1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5203_06 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE1LA_1RF1LE_1RF0LB_1RA1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5203_07 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LE1RD_0RC0LE_0LF0LG_1RD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_1RE1LD_0LC0RE_0RF0RG_1LD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5203_08 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LF1RD_0LE1RG_1LA1LF_0LD0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5203_09 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RE0RD_1LE1RG_0LF0RE_0RA1LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5203_10 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RF0RB_1RC1LE_0LF1LD_1RG1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5203_11 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RG1LA_0RA1LE_0LF0LC_1LG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5203_12 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RG1LA_0RF1LE_1RF0LB_1RA1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5203_13 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RG1LA_0RF1LE_1RF0LB_1RA1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5203_14 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0LD_1LB0RF_0RD1RF_0RG0LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
