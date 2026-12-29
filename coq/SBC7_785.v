(* SBC7_785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_785_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LD_1LB0RF_1RB0LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0RE_0LC0RF_1RB1LD_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_785_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1LB_0LF1RC_1RE1RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_785_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1LB_0LF1RC_1RE1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1LD_1RA0RF_1RB1RD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_0LG1LD_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_1RB1LD_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_785_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_1RB1LD_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_1RB1LD_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_1RB1LD_0LC0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_1RB1LD_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC1RF_1RB1LD_0LC0RE_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_785_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE0LD_1LB1LF_0LD1LA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RE0RD_1RB1RF_0RD1RA_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_785_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE1LA_0LB0LF_0LC1RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RE1RA_0RB0RF_0RC1LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_785_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE1LA_0LB0LF_0LC1RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RE1RA_0RB0RF_0RC1LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
