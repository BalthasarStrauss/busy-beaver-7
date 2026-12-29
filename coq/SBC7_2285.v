(* SBC7_2285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2285_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_1LB0LA_0RF1RB_1RB---_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_1RB0RA_0LF1LB_1LB---_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2285_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_1LB0LF_0RF---_1RB0LB_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_1RB0RF_0LF---_1LB0RB_0LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2285_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_1LB0LF_0RF---_1RB0LB_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_1RB0RF_0LF---_1LB0RB_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2285_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LC_1RF1LG_0RG1LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RC_1LF1RG_0LG1RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LE_1RF1LB_0RB0LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RE_1LF1RB_0LB0RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LE_1RF1LB_0RB0LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RE_1LF1RB_0LB0RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LE_1RF1LB_0RB0LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RE_1LF1RB_0LB0RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_0RF1LB_1LA0RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_0LF1RB_1RA0LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_08 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_0RF1LG_1LA0RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_0LF1RG_1RA0LC_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_0RF1LG_1LA0RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_0LF1RG_1RA0LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0LB0RB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0RB0LB_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_11 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0LB0RB_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0RB0LB_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB---_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB---_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2285_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_---0LA_1RF1LB_0RB---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_---0RA_1LF1RB_0LB---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
