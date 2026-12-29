(* SBC7_211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1LA_1LF0LB_1LB0RB_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1RA_1RF0RB_1RB0LB_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_01 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1LA_1LF0LB_1LB0RB_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1RA_1RF0RB_1RB0LB_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1LA_1LF0LB_1LB0RB_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1RA_1RF0RB_1RB0LB_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1RD_1LF0LB_1LB0RB_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1LD_1RF0RB_1RB0LB_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_211_04 : ~halts (TM_from_str "1RB---_0LC1LB_0RF1LD_0LE0LC_1RF0RA_1RG0RG_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_211_05 : ~halts (TM_from_str "1RB---_0LC1LB_0RF1LD_0LE0RB_1RF0RA_1RG0RG_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_211_06 : ~halts (TM_from_str "1RB---_0LC1LB_1LF1LD_0LE0RF_1LB1LA_1RD0RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RB_1RF1RD_0RE0LF_1RB1RA_1LD0LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_211_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RC1RD_1RE0RG_1LF1RA_1LA0LF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_08 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0LG_1RA1RF_0RG0RG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_09 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0LG_1RA1RF_1LE0RG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_10 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0LG_1RB1RF_0RG0RA_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_11 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_0LC0RE_0RF0LA_1RB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_12 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_0LC0RE_0RF0LA_1RB1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_211_13 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_0LC0RE_0RF0LF_1RB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_211_14 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1RD_0LB1RF_0RD1LC_0RG0RA_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
