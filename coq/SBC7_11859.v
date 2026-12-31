(* SBC7_11859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11859_00 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LG_0RD1LE_1RA0RB_0RE0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11859_01 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD1RA_0LE---_1LA1LG_0RC0RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11859_02 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD1LE_1RA0RD_1RC0LA_0RE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11859_03 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LD---_1RE1LD_1RA0LF_0RA0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11859_04 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LD0RF_1RE1LC_0RA---_0RG0LB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11859_05 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LD0RF_1RE1LC_0RA---_0RG0RB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_11859_06 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LD0RG_1RF1LE_0LC0RA_0RA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1LC_0RD0LG_1LF1RE_0RC0LA_0LA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_11859_07 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LD0RG_1RF1LE_0LC0RA_0RA---_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1LC_0RD0LG_1LF1RE_0RC0LA_0LA---_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11859_08 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11859_09 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD0LF_1LE1RG_0LA0RC_1LE---_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11859_10 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD0LF_1LE1RG_0LA0RC_1LE---_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11859_11 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD0RG_0LE0RA_1LD---_1LG0LA_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11859_12 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD0RG_1LE0RA_1LD---_1LG0LA_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11859_13 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD1RG_0LE0RA_1LD---_1LG0LA_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11859_14 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD1RG_1LE0RA_1LD---_1LG0LA_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
