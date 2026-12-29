(* SBC7_7309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7309_00 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_---1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_---1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7309_01 : ~halts (TM_from_str "1RB1LB_1LC0RA_1RD0LB_1RE0LD_1RF0LD_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7309_02 : ~halts (TM_from_str "1RB1LB_1LC0RA_1RD0LB_1RE0LD_1RF0LD_0RE1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7309_03 : ~halts (TM_from_str "1RB1LB_1LC0RA_1RD0LB_1RF0LE_1RD0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7309_04 : ~halts (TM_from_str "1RB1LB_1LC0RA_1RD0LB_1RF0LE_1RD0LE_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_05 : ~halts (TM_from_str "1RB1LB_1LC0RB_1RE0LD_0RC1LF_1LD1RB_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LB_1LE0RD_0LC1RF_1RD1LB_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_06 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE0LD_0RE1LF_1RA1LC_0RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE0RD_0LE1RF_1LA1RC_0LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_07 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE0LD_0RE1LF_1RA1LC_1LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE0RD_0LE1RF_1LA1RC_1RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_08 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_09 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG1RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG1LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_10 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE1LD_0RB---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE1RD_0LB---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7309_11 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE1LD_0RB0LG_1RD1LF_0LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE1RD_0LB0RG_1LD1RF_0RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_12 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LF1RD_0RB0LE_---0LC_1RD1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RF1LD_0LB0RE_---0RC_1LD1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7309_13 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LF1RD_0RB0LE_---0LC_1RD1LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RF1LD_0LB0RE_---0RC_1LD1RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_7309_14 : ~halts (TM_from_str "1RB1LB_1LC0RC_0RE1RD_0LA0RE_0RF0LD_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.
