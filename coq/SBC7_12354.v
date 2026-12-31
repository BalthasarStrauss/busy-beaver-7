(* SBC7_12354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12354_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA1RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12354_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE1LF_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE1RF_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12354_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE1RG_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE1LG_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE1RG_1LC0LF_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE1LG_1RC0RF_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RG0LD_1LE1LA_0LF0LF_0LC1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LG0RD_1RE1RA_0RF0RF_0RC1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12354_08 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RA0LD_0LE1LC_1RF1RB_1LE---_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12354_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RE0LD_1LA1LC_1RA1RF_1RC0RD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12354_10 : ~halts (TM_from_str "1RB1RG_1LC0RC_---0RD_1RA0LE_1LF1RF_1LD0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_11 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LD0LB_0LE0RF_1RF1LD_0RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_12 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LD0LD_0LE0RF_1RF1LD_0RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_13 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LD0RC_1RE1LF_0RB---_0LG0LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RD0LC_1LE1RF_0LB---_0RG0RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12354_14 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LD0RC_1RE1LF_0RB---_0LG1LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RD0LC_1LE1RF_0LB---_0RG1RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
