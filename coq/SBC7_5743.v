(* SBC7_5743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_00 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG0RE_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_01 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG1LF_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_02 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG1LG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5743_03 : ~halts (TM_from_str "1RB0RE_0LC0RB_1LD0LB_1RA0LF_0RF---_1RG0LE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LB_1RD0RB_1LA0RF_0LF---_1LG0RE_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5743_04 : ~halts (TM_from_str "1RB0RE_0LC0RB_1LD1LC_1LA0LB_1RD1RF_1RG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LB_1RD1RC_1RA0RB_1LD1LF_1LG0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_05 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RD1LD_0LE0LG_1LB0RF_0RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_06 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RD1LD_0LE1LB_1LB0RF_0RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_07 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RD1LD_0LE1LF_1LB0RF_0RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_5743_08 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RD1LD_0LE1RA_1LB0RF_0RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5743_09 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5743_10 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_5743_11 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RG0RD_0LE1RA_1LF---_0LC1LG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_5743_12 : ~halts (TM_from_str "1RB0RE_0LC0RC_---1RD_1LE0RA_1LF1LE_1RD0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_---1LD_1RE0LA_1RF1RE_1LD0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_5743_13 : ~halts (TM_from_str "1RB0RE_0LC0RC_0LF1LD_0LE1RA_1LC1RG_1RD0RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_5743_14 : ~halts (TM_from_str "1RB0RE_0LC0RC_0LF1LD_0LE1RA_1LC1RG_1RD1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
