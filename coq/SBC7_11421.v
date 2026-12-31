(* SBC7_11421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11421_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA---_1RG0LE_1LF1LE_1RB0LB_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA---_1LG0RE_1RF1RE_1LB0RB_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11421_01 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LD_0RG1LE_1LF1LB_1RG1LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11421_02 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0RA_---1LE_0LE0LF_0LC0LG_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0LA_---1RE_0RE0RF_0RC0RG_1RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11421_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1LD_1RF0RE_0LD0LG_1LC0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11421_04 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RE_1LF0LE_1RA1LF_0LG0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11421_05 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RE_1LF0LE_1RA1LF_1LG0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11421_06 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RE_1LF0LE_1RA1LF_1LG0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11421_07 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RE_1LG0LE_1RA0RF_0LD---_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11421_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RE_1LG0LE_1RA0RF_0LD---_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11421_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RG_1LE0RE_0LF0LD_0LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11421_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RG_1LF0LE_1RA0LA_0RD0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11421_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RG_1LF0LE_1RA1LF_1RF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_11421_12 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RG_1LG0LE_1RA1LF_---0LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11421_13 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB---_0LE0RF_1LF0LE_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11421_14 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB---_0LE0RF_1LF0LE_1RG1LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
