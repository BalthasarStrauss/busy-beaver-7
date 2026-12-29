(* SBC7_1478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_02 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0RD1LE_0LA---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_03 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0RD1LE_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_04 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0RD1LE_0LA0RB_0RE1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_05 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0RD1LE_0LA0RB_0RE1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_06 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0RD1LE_0LA0RB_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1478_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_1LE---_0LA0RA_0RC0LB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LF_1RE---_0RA0LA_0LC0RB_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1478_08 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_1LE---_0LA0RA_1RF0LE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LF_1RE---_0RA0LA_1LF0RE_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1478_09 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD1LA_0RE0LF_1LF0LB_0LC0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD1RA_0LE0RF_1RF0RB_0RC0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1478_10 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD1LA_0RE0LF_1LF1RD_0LC0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD1RA_0LE0RF_1RF1LD_0RC0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1478_11 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD0RG_0LE---_1LA0LF_0LC1LG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1478_12 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1478_13 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1478_14 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
