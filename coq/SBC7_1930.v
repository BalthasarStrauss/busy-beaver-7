(* SBC7_1930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1930_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD0LA_1LE1RF_1LF---_1RA1LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1930_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD0LA_1LE1RF_1LF1LG_1RA---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1930_02 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD0LC_1LE1RA_0LF0RB_0LA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1930_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD0RE_1RE1LF_0LD1RA_1LG---_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1930_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD1RF_1LE1RA_0LF0RB_0LA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1930_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB1LD_0LE---_1LF1RE_1RG0LC_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_1930_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB1RD_1LE1RE_0RA0LF_0LA---_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1930_07 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB1RD_1LE1RF_0LA0LE_0RA---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1930_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB1RD_1LE1RF_0LA0LE_0RA---_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_1930_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB1RD_1LE1RF_0LA0LE_0RA---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1930_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD---_1LE1LA_1LF0LD_1RE1LC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD---_1RE1RA_1RF0RD_1LE1RC_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1930_11 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD---_1LE1LG_1LF0LD_1RE1LC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD---_1RE1RG_1RF0RD_1LE1RC_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1930_12 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_0LE---_1LG1LF_0RA1RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1930_13 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_0LE---_1LG1LF_0RA1RA_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_1930_14 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE---_1LA0LF_1LE1RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0LA_0RE---_1RA0RF_1RE1LE_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
