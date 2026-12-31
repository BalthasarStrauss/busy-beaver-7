(* SBC7_12227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12227_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RE1LD_0LB1RB_0RA1LC_0LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LE1RD_0RB1LB_0LA1RC_0RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12227_01 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RE1LD_0LB1RD_0RA1LC_0LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LE1RD_0RB1LD_0LA1RC_0RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12227_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0LD_0RE1RD_1LB---_0RA1LB_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12227_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0LD_0RE1RD_1LC---_0RA1LB_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12227_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0LD_1RE1RD_1LB---_0RA1LB_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12227_05 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF1RD_0LE0RA_0LC1LE_1RA---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12227_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF1RD_0LE0RA_0LC1LE_1RA---_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12227_07 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LE1LD_1LB---_1RF0RD_0RA0LG_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12227_08 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LE1LD_1LB---_1RF0RD_0RA0LG_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12227_09 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LE1LD_1LB---_1RF0RD_0RA0RA_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12227_10 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LE1LD_1LB---_1RF0RD_0RA0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12227_11 : ~halts (TM_from_str "1RB1RG_0LC0RG_0RE1LD_1LE0RF_1RF0LD_0LE0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12227_12 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LA0RD_1RE0RF_1RF0LG_0RB---_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12227_13 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE1LD_1LB---_1RF0LC_0RA0RA_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12227_14 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE1LD_1LB---_1RF0LC_0RA0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
