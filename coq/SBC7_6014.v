(* SBC7_6014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1RD_1RF0LB_1RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1RD_1RF0LG_1LC1RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1RD_1RF0LG_1RC1RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6014_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1LA1LF_1RB0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1RA1RF_1LB0LA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6014_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1LA1LF_1RB0RE_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1RA1RF_1LB0LE_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6014_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1LE1LF_1RB0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1RE1RF_1LB0LA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LA0LD_1LA1LC_1RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LA0LD_1LA1LC_1RF1LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LA0LD_1LA1RC_1RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6014_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LA0LD_1LA1RD_1RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6014_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1LC_1LA0LF_1RD1RA_0LC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1RC_1RA0RF_1LD1LA_0RC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6014_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_0LE0LG_1RF0LA_0RB1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_0RE0RG_1LF0RA_0LB1LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6014_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_0RA0LF_1RA0LC_0LG1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_0LA0RF_1LA0RC_0RG1RC_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6014_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_0RA0LF_1RA0LC_1LG1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_0LA0RF_1LA0RC_1RG1RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6014_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_0RA0LF_1RA0LC_1LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_0LA0RF_1LA0RC_1RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
