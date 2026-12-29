(* SBC7_6444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6444_00 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0LE_0LD1LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6444_01 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0LG_0LE---_1LE0LF_1RF1RB_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6444_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1LB_0LE0LE_1LF0LG_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6444_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1LB_0LE0LE_1LF1LG_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6444_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1LB_1LC0LE_1LF1LG_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6444_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1LG_0LE0LC_1LF---_1RA0LD_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_6444_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_1LE1LE_1LF0LC_0RG0LD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD---_1RE1RE_1RF0RC_0LG0RD_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6444_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_1LF0LE_1LA1LD_0LG0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD---_1RF0RE_1RA1RD_0RG0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6444_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LE_0LC1RD_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6444_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LE_1LB0RD_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=- *)
Lemma sbc7_6444_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RE_0LE0LE_1LA1LF_0RG1RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_6444_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LB_0RD0LE_1LA0LC_1RG0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6444_12 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LB_1LE0LD_0LF0RB_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6444_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RG_1RA1LE_1RD0LC_1RC---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6444_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LD_0LC1LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
