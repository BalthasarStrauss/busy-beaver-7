(* SBC7_4286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4286_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RG1LD_1RE1RF_0RB0RF_0RB---_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4286_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RG1RD_0RE---_1LF1RC_0LA0RB_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4286_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_---0RD_1LA1LB_1LF0RF_0LG1LD_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_---0LD_1RA1RB_1RF0LF_0RG1RD_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_0RB1LA_1RF0LA_1RA0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4286_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_0RB1LA_1RF1RF_1RA0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1010 d1a=- *)
Lemma sbc7_4286_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_1LA0LA_1RF1RE_1LA0RF_1LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1LA---_1RF0RE_1LA0LC_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA0LD_1RA---_1LF0LE_1RA0RC_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_07 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1LA---_1RF0RE_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA0LD_1RA---_1LF0LE_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4286_08 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1RE0LC_1LF1RB_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA0LD_1LE0RC_1RF1LB_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4286_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1RE0LC_1LF1RB_0RA1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA0LD_1LE0RC_1RF1LB_0LA1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA1RD_0RE---_1RF0RA_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA1LD_0LE---_1LF0LA_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA1RD_0RE---_1RF0RE_1LA0LC_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA1LD_0LE---_1LF0LE_1RA0RC_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA1RD_0RE---_1RF0RE_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA1LD_0LE---_1LF0LE_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4286_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LE0RD_0RB---_1RF0RC_0LG1RB_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4286_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LE0RD_0RB---_1RF0RC_1LA1RB_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
