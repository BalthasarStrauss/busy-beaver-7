(* SBC7_5958.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5958) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_0RF1RA_1RB1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_0RF1RA_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_1RC1RA_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_1RC1RA_1RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_1RC1RA_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_1RF1RA_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_1RF1RA_1RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5958_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_1RF1RA_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5958_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_0RE0LF_---1LA_1LC1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_0LE0RF_---1RA_1RC1LG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5958_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1LE1RC_0LF0LB_0RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1RE1LC_0RF0RB_0LG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5958_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_0RG1RA_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5958_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5958_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_0RG1RE_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5958_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_1RG0RA_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5958_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_1RG0RE_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
