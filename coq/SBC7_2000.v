(* SBC7_2000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2000_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LA_---0LE_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2000_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LA_---1LE_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2000_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1LA_1LE0RG_1LF---_1LB0LE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD1RA_1RE0LG_1RF---_1RB0RE_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_2000_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1LG_1RE1RA_0LD1RF_0RB---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2000_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA---_1LE1RB_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA---_1RE1LB_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2000_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1LE1RA_0RE1RF_0LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2000_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1LE1RA_0RE1RF_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2000_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_0LG0RF_0RB---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2000_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_0RG0RF_0RB---_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2000_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0LF_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2000_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0LF_0RG1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2000_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2000_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0RF_0RG---_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2000_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2000_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
