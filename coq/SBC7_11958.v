(* SBC7_11958.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11958) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11958_00 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD0LE_1RE1RA_0LA0LF_1LC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_11958_01 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD0LG_1LE---_0LA0RA_1LC1RA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=111101 d1a=1111 *)
Lemma sbc7_11958_02 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD0RG_1LE1LB_0LF1LD_1LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LC_1LD0LG_1RE1RB_0RF1RD_1RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11958_03 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD1LE_0LE---_1LA0LC_0RG1LG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11958_04 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD1LE_0LE---_1LA0LC_0RG1RG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11958_05 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD1LE_0RE1LF_1LC0RA_0RG0LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11958_06 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD1RA_0LE0RG_0LA1LE_1LG---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11958_07 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD1RA_0LE1RE_1RC1LF_1LD0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11958_08 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_0LD1LE_1LA0LD_0RG1LG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_11958_09 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_0LD1LE_1LA0LD_0RG1RG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11958_10 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_0RE1RG_1LF0RA_1LG0LD_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11958_11 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_0RE1RG_1LF0RA_1LG1LF_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11958_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_1LE0LB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11958_13 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_1LE0LB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11958_14 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD---_1LE0LD_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.
