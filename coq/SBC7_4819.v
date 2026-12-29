(* SBC7_4819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_4819_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LC_0LC1LC_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE0RC_0RC1RC_0LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_4819_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LC_0LC1LC_0RG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE0RC_0RC1RC_0LG1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_4819_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LD_0LC0RF_0RG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE0RD_0RC0LF_0LG1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D D (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_4819_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LD_0LC1LC_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE0RD_0RC1RC_0LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D D (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_4819_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LD_0LC1LC_0RG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE0RD_0RC1RC_0LG1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D D (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4819_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1LA1LE_---0LF_1LD0LC_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1RA1RE_---0RF_1RD0RC_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4819_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1LA1LE_---0LF_1LD0LC_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1RA1RE_---0RF_1RD0RC_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4819_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1LA1LE_---0LF_1LG0LC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1RA1RE_---0RF_1RG0RC_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4819_08 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4819_09 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_4819_10 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LA1LD_0LC0LE_1RE0RF_1LG0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_1RA1RD_0RC0RE_1LE0LF_1RG0RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_4819_11 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LA1LD_0LC0LE_1RE0RF_1LG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_1RA1RD_0RC0RE_1LE0LF_1RG0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4819_12 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_0LE0LC_1LF1LF_1RA---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_1RG1RD_0RE0RC_1RF1RF_1LA---_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4819_13 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_0LE0LC_1LF1LF_1RA---_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_1RG1RD_0RE0RC_1RF1RF_1LA---_1RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4819_14 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LE0RD_1RA1LC_1LD0RF_1RG---_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
