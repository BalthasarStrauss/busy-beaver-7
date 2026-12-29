(* SBC7_3650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_3650_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_0LE---_1RB0LF_1LE1LA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_0RE---_1LB0RF_1RE1RA_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3650_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_---1RE_1LF1RG_0RD0LA_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3650_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1LG1RE_1LF0RD_0RD0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3650_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1LG1RE_1LF1RD_0RD0LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_3650_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1RA1RE_1LF0RE_0LG0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3650_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1RA1RE_1LF0RF_1LG0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3650_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RE_---1RE_1LA0LF_1LG1RC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3650_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RE_---1RE_1LA0LF_1LG1RE_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3650_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RE_1LA1RD_1RB1LF_0RF0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3650_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RF_0LE1RE_1LA0RC_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3650_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RF_1RE0RC_1LA0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3650_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LG_0LA0RE_0RF1LC_1LC1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3650_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LG_1RG0RE_1LF0RA_0LC---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3650_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LG_1RG0RE_1LF0RG_0LC---_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3650_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_0LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_0RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.
