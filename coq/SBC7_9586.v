(* SBC7_9586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LE_1RB0LA_0RF1RG_---0LC_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LE_1RE0LA_0RF1RG_---0LC_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_---0LA_1LF0LC_0RD1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RB0LA_0RE0LC_---1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RB0LA_0RE0LC_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RF0LA_0RC1LG_1LD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RF0LA_0RE0LC_---1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RF0LA_0RE0LC_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9586_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_0RF0LA_0LC0LF_1LA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RG_0LF0RA_0RC0RF_1RA0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_0RF0LA_0RE0LC_0RA1LA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_0RF0LA_0RE0LC_0RA1RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_1RB0LA_0RE0LF_1LD---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_1RB0LA_0RF0LC_0RA0LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9586_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_1RB0LA_0RF0LC_1RB0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9586_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_1RF0LA_0RE0LC_0RA0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
