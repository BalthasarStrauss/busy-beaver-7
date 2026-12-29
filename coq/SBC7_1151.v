(* SBC7_1151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1151_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1151_01 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1151_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1151_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1151_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LF0LD_1LE0RF_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RF0RD_1RE0LF_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1151_05 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LF0LD_1LE1RC_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RF0RD_1RE1LC_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1151_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RB0LD_0LE0RE_1RC0LA_0LA1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1151_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RB0RD_---0LE_1LA0RF_1RG1RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1151_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RB0RD_1RF0LE_1LA0RD_1RE0LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_1151_09 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE1LD_0LC1LA_0LF---_1LG0RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE1RD_0RC1RA_0RF---_1RG0LG_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1151_10 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RF0RD_1RF0LE_1LA0RD_1RE0LG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1151_11 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RG0LD_1RE0LA_0RF---_0LA1RC_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1151_12 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_1LE0LB_1LA0RF_0LD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA0RD_1RE0RB_1RA0LF_0RD1LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1151_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_1LE1LD_0LB1LG_1RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA0RD_1RE1RD_0RB1RG_1LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1151_14 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0RD_1RF1LE_0RE0LC_1RC1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
