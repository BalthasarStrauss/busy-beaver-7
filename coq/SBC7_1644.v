(* SBC7_1644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1644_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_0RF0LB_1LA0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_0LF0RB_1RA0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1644_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_0RF0LB_1LA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_0LF0RB_1RA1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1644_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_1RF0LB_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_1LF0RB_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1644_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1644_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0RE0LC_1RF1RG_---0LD_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0LE0RC_1LF1LG_---0RD_1RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1644_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_0LE---_0RF1RE_0RA0LE_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1644_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_0LE---_1RD0RF_0RA0LE_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1644_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_0LE0LE_0RF0RD_0RA---_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1644_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1RD_1RB1LE_0LC1LF_1LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1LD_1LB1RE_0RC1RF_1RA---_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1644_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1RD_1RB1LE_0LF1LF_1LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1LD_1LB1RE_0RF1RF_1RA---_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1644_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE1LD_0RA1RF_0LB0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1644_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE1LD_0RA1RF_1LB0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1644_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE1LD_0RA1RF_1RE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1644_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE1LD_0RA1RF_1RE0RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1644_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE1LD_1RA1RF_1RE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
