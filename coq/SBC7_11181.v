(* SBC7_11181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11181_00 : ~halts (TM_from_str "1RB1RC_1RC0RC_0RD1RG_1RE0LE_1LF---_0LA1LF_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11181_01 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RE_1RF0LC_0LF---_0LG0RF_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11181_02 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RB_1RE0LG_1RF1LE_0LG1LA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11181_03 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RG_1LD0LE_---1LF_0LA1LF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11181_04 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RG_1RE0LF_0LD---_0LA1LF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11181_05 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RG_1RE0LF_0LD---_0LA1LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11181_06 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RG_1RE0LF_1LD---_0LA1LF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11181_07 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RG_1RE0LF_1LD---_0LA1LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11181_08 : ~halts (TM_from_str "1RB1RC_1RC0RD_0LB---_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11181_09 : ~halts (TM_from_str "1RB1RC_1RC0RD_0LB0RA_1LE---_0LF1LG_1RD0LC_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11181_10 : ~halts (TM_from_str "1RB1RC_1RC0RD_0LB0RA_1LE---_0LF1RG_1RD0LC_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11181_11 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LB0RF_0LC1LE_0LD0RA_1RG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LD_1RB0LF_0RC1RE_0RD0LA_1LG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11181_12 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LB1LE_---1RE_1LF0LG_1LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LD_1RB1RE_---1LE_1RF0RG_1RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11181_13 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD---_0RE1LF_0LF0RA_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11181_14 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD---_0RE1LG_0LF0RA_1LG1RF_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
