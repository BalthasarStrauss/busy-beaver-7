(* SBC7_936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_936_00 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_0RE0RA_1LD0LF_1LG1LD_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_936_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE0RA_1LC1LC_1LG1LD_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_936_02 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1RE0LC_1LB0RA_0LG0RB_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_936_03 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1RE1RE_1LB0RA_0LG0RB_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_936_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE0RA_1LB0LG_1LE0RB_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE0LA_1RB0RG_1RE0LB_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_936_05 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE1RA_1LB0LG_1LE0RB_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE1LA_1RB0RG_1RE0LB_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_936_06 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE1RA_1LB0LG_1LE0RB_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE1LA_1RB0RG_1RE0LB_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_936_07 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1RE0RA_0LB1LC_1LE0RC_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_936_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1RE0RA_0LB1LC_1LE0RE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_936_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1RE0RA_0LB1LC_1LE1RC_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_936_10 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LB_1RE0RC_1RF0RG_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_936_11 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LB_1RE0RC_1RF0RG_0LG0LC_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_936_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LB_1RE0RC_1RF1RB_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_936_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LB_1RE0RC_1RF1RB_0LG0LC_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_936_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LE_1RE0RC_1RF1RB_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.
