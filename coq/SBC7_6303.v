(* SBC7_6303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6303_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RG0LD_1RE0LG_1RA0LG_0LE---_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6303_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RG0LD_1RE0LG_1RA0LG_0LE---_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6303_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RG0LD_1RE0LG_1RA0RF_0LE---_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6303_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RG0LD_1RE0LG_1RA0RF_0LE---_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6303_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_1LA---_1LC1RG_0LE1LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_1RA---_1RC1LG_0RE1RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6303_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LC0LD_1RE1LF_1RA1RG_0LE0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100000 d1=101010 d1a=10101 *)
Lemma sbc7_6303_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LB_1RE1RG_0RA1LF_1RC0LD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_6303_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_0LE0LG_1LF1RA_1RG---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_0RE0RG_1RF1LA_1LG---_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6303_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_0LE0LG_1LF1RA_1RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_0RE0RG_1RF1LA_1LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6303_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_0LE0LG_1LF1RG_1RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_0RE0RG_1RF1LG_1LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6303_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LB_0RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6303_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LB_0RG---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6303_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LB_0RG---_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6303_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LC_0RG---_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6303_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LC_0RG---_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
