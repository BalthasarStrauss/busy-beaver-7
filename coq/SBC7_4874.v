(* SBC7_4874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_4874_00 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB1LE_1RA1LC_0RF0LF_1LG1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_4874_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB1LE_1RA1LC_0RG0LF_---1RE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_4874_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB1LE_1RA1LC_1LF0RF_1LG1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_4874_03 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB1RE_1RA1LC_1LE1LF_0LG0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4874_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_0RD---_1LE1LA_0LF1LD_1RG0LE_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_0LD---_1RE1RA_0RF1RD_1LG0RE_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_4874_05 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RA_0LE0LE_1LF---_1LG0LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LA_0RE0RE_1RF---_1RG0RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_4874_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RA_0LE0LE_1LF---_1LG1LG_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LA_0RE0RE_1RF---_1RG1RG_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4874_07 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4874_08 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RF_0LC0LE_1RA1LG_0RE---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4874_09 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RF_0LC0LE_1RA1LG_0RE---_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4874_10 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RF_0LC0LE_1RA1LG_0RE---_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4874_11 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RF_0LC0LE_1RA1LG_0RE---_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4874_12 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RG_0LE0LE_1LF0RE_1RA0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=1 *)
Lemma sbc7_4874_13 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RG_0LF0LE_1LF0LB_1RA0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4874_14 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LA_0LF0LE_1LD---_1RB0LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RA_0RF0RE_1RD---_1LB0RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
