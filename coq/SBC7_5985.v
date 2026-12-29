(* SBC7_5985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5985_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1LF1RA_0LF1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1RF1LA_0RF1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5985_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1LB1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1RB1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5985_02 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5985_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1LC1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1RC1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5985_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1LC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1RC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_5985_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1LF1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1RF1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5985_06 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1LF1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1RF1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5985_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_0RG1RE_1RC1RF_1RA0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=011 d1a=011 *)
Lemma sbc7_5985_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LD_1LC1RA_0RC0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [0;1;1] [1;1;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=011 d1a=011 *)
Lemma sbc7_5985_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LD_1LC1RA_0RC0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5985_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE0LD_1RA0LB_1LC0RF_1RC1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5985_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE0LD_1RA0LE_0LA0RF_1RC1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5985_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE0LD_1RA0LE_1LC0RF_1RC1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5985_13 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0LC_1RE1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5985_14 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0LC_1RE1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
