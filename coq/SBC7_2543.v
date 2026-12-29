(* SBC7_2543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_00 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RF1RD_0RE1LG_1LA1RC_0LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_01 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RF1RD_0RE1LG_1LF1RC_0LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_02 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RG1RD_0RE0LB_1LA1RC_---0LA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2543_03 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RD_0LE1RG_1RF1LC_0RC---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LD_0RE1LG_1LF1RC_0LC---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_04 : ~halts (TM_from_str "1RB0LD_0LC1LF_1RD0RB_0RE1LG_1LA1RC_---0RD_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2543_05 : ~halts (TM_from_str "1RB0LD_0LC1LF_1RD1LB_0RE0LF_1RA1RC_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_2543_06 : ~halts (TM_from_str "1RB0LD_0LC1LF_1RE0LD_1LE1LC_1RF0RB_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2543_07 : ~halts (TM_from_str "1RB0LD_0LC1LG_---0RD_1RE0LB_1RF1RE_1LD0RG_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_---0LD_1LE0RB_1LF1LE_1RD0LG_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_08 : ~halts (TM_from_str "1RB0LD_0LC1LG_0LD1RD_0RE0RB_1LF1RA_0LA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_09 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RD1RD_0RE0LB_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_10 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RD1RD_0RE1RF_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2543_11 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2543_12 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RG1RD_0RE1LF_1LF1RC_0RB---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2543_13 : ~halts (TM_from_str "1RB0LD_0LC1LG_1LD0RC_0LE0RE_1RF1LG_0RG---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_1RD0LC_0RE0LE_1LF1RG_0LG---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_2543_14 : ~halts (TM_from_str "1RB0LD_0LC1LG_1LD0RC_1LE0RE_1RF1LG_---0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_1RD0LC_1RE0LE_1LF1RG_---0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
