(* SBC7_11054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11054_00 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RA1LD_1RF0LE_1LA0LE_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11054_01 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RB1LD_1RF0LE_1LA0LB_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11054_02 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RB1LD_1RF0LE_1LA0LE_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11054_03 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RD0LC_1LE0RF_1RF1LC_---1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_11054_04 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RD0LD_1RF1LE_0LB0RF_0RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_11054_05 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RD0LD_1RF1LE_0LB1RC_0RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11054_06 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RF1LD_0LE1RB_0LC1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11054_07 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11054_08 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11054_09 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11054_10 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RG1LD_0LF0LE_0RA0RG_0LC1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11054_11 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RG1LD_0LF0LE_0RA0RG_0LC1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11054_12 : ~halts (TM_from_str "1RB1RC_1LA0RE_---0LD_0LF1LE_1LF0RG_1LA0RC_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_---0RD_0RF1RE_1RF0LG_1RA0LC_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11054_13 : ~halts (TM_from_str "1RB1RC_1LA0RE_---0LD_0LF1LE_1LF0RG_1LA0RC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_---0RD_0RF1RE_1RF0LG_1RA0LC_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11054_14 : ~halts (TM_from_str "1RB1RC_1LA0RE_---0LD_0LF1LE_1LF0RG_1LA0RC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_---0RD_0RF1RE_1RF0LG_1RA0LC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
