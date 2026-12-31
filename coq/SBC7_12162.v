(* SBC7_12162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12162_00 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0RE_0LE0LF_1LA1LA_0RB1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12162_01 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0RE_0LE0LF_1LG1LF_0RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12162_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD---_0LE1LD_1RE1RF_0LD1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12162_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD---_0LE1LD_1RE1RF_1LB1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12162_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD---_1RE1LD_0RA1RA_0LG0RE_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12162_05 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LD_0LB1LE_1RA1LB_1RA---_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12162_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LD_1LB1LE_1RA1LB_1RA---_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12162_07 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LE_0RB0RE_1LB1LF_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_12162_08 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LE_1RG0RE_1LB1LF_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12162_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_0RE1RE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12162_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_1RA1RE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12162_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RE_1LF0LC_0RF---_1LA0LD_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0LE_1RF0RC_0LF---_1RA0RD_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12162_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RE_1RE1LC_0RA0LB_0RC---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12162_13 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RF_1LE1RD_1RA1LF_0RA0LC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12162_14 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD1LC_1RE1LC_1RA---_0RD1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.
