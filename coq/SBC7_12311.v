(* SBC7_12311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0LD_0LB---_1RF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12311_01 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RA_1LE---_1RA0LF_1LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_02 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RB_0LB---_1LF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_03 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RB_0LB---_1RF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12311_04 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RC_0LB---_1LF0LC_1RA1LF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_05 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RC_0LB---_1LF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_06 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RC_0LB---_1RF0LC_1RA1LF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12311_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RC_0LB---_1RF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_08 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RD_0LB---_1LF0LC_1RA1LF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_09 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RD_0LB---_1LF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_10 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RD_0LB---_1RF0LC_1RA1LF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12311_11 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RD_0LB---_1RF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12311_12 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RD_1LE1RG_1RA0LF_1LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12311_13 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LB1LG_0LF0LA_0LD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_0RD1LF_1RB1RG_0RF0RA_0RD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12311_14 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LE---_0LA1LB_0RG0RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
