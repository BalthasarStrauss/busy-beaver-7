(* SBC7_12304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12304_00 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD0RA_1RE---_1LF0LC_1RC0LE_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12304_01 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD0RA_1RE---_1LF0LC_1RC0LE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12304_02 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD0RA_1RE---_1LF1LC_1RC0LE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12304_03 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD1RB_0RE0LG_1LF1LC_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD1LB_0LE0RG_1RF1RC_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12304_04 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD1LE_1LB1RF_0LF0RA_1RC0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12304_05 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE1LF_1RD0LC_1RA1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12304_06 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE1RF_1RD0LC_1RA1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12304_07 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0LE_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12304_08 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0LE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12304_09 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0LE_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12304_10 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0LE_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12304_11 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12304_12 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0RG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12304_13 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LF0LC_1RC0RG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12304_14 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LG1LF_0RF0LC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
