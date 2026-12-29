(* SBC7_3737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_0LG1LC_0RD0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_1LA1LC_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_1LD1LC_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_1LD1LC_0RG0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_1LG1LC_0RA0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_1LG1LC_0RD0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB0LE_1LG1LC_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3737_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_0LF0LE_1LA0RD_1LE---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3737_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1LE0LD_1RF0LD_1LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_3737_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1LF0LA_1RD1LD_---0LB_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3737_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1RF0LE_1LD0LE_1LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3737_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_1LA1LD_0LF0RA_0RC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_1RA1RD_0RF0LA_0LC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3737_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_1LA1LD_0LF0RA_0RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_1RA1RD_0RF0LA_0LC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3737_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_1LA1LD_0LF0RA_0RC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_1RA1RD_0RF0LA_0LC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3737_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_1LA1LD_1LF0RA_0RD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_1RA1RD_1RF0LA_0LD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
