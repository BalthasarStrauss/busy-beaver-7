(* SBC7_12157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12157_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB1LA_---1RE_1LF0LG_1LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LD_1RB1RA_---1LE_1RF0RG_1RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12157_01 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB1LE_---1RE_1LF0LG_1LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LD_1RB1RE_---1LE_1RF0RG_1RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12157_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD---_0RG1RE_1LF1LE_1RG0LE_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12157_03 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD---_0RG1RE_1LF1LE_1RG0LE_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12157_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD---_0RG1RE_1LF1LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_0RG---_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_06 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_0RG---_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_07 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12157_08 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_09 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_10 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_0LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12157_11 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_12 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12157_13 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LA0LE_1RA1LD_1RG---_1LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12157_14 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0RC0LE_1LF0LE_1RC0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
