(* SBC7_11556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11556_00 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA1LD_0LB1LC_0RG0RA_1RA---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11556_01 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA1LD_0LB1LC_0RG0RA_1RA---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11556_02 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA1LD_0LE0RB_1LB0RD_1LA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11556_03 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_0RA---_0LB0LB_0RG0LE_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_04 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_0RA---_0LB0RD_1RG0RE_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_05 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_0RA---_0LB0RD_1RG0RE_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_06 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_0RA---_1LA0LB_0RG0LE_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_07 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_0RA0LE_0LB---_0RG1LF_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_08 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_0RA0LE_0LB---_0RG1LG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11556_09 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_1LA---_0RG0LB_0RA0LE_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11556_10 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RD1LB_1LA0RG_0RD0RA_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_11 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RE1LD_0LE0LF_1LA0LB_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LF_1LE1RD_0RE0RF_1RA0RB_0LG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_12 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RE1LD_0LE1LB_1LA0LB_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LF_1LE1RD_0RE1RB_1RA0RB_0LG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11556_13 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11556_14 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RF1LD_0LE0LF_1LA0LB_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LF_1LF1RD_0RE0RF_1RA0RB_0LG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
