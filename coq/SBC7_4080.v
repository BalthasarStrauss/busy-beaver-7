(* SBC7_4080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_0RB1RE_0LC---_1LA0LB_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_0RB1RE_0LC---_1LA0LB_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_1RB0RE_0RB---_1LA0LB_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_1RB0RE_0RB---_1LA0LB_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_1RB0RE_0RB---_1LA0LB_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_1RB0RE_0RB---_1LA0LB_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4080_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF1RD_---0RE_0RB1LC_1LA0LB_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4080_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF1RD_0RB0RE_0RB---_1LA0LB_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1LA_0LB0LG_1RA---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_1RE1RA_0RB0RG_1LA---_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1LA_1LF1LC_0LC---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_1RE1RA_1RF1RC_0RC---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1LA_1LF1LC_0LC---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_1RE1RA_1RF1RC_0RC---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1LG_1LF1LC_0LC---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_1RE1RG_1RF1RC_0RC---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LA0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LA0RE_0RB1LA_1LA1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4080_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LA0RE_0RB1LC_1LA1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
