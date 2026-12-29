(* SBC7_6404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_6404_00 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_6404_01 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_6404_02 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_6404_03 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_6404_04 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0LD_1RE1LC_0RE1RA_1LD0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6404_05 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0RA_1LE0LD_1LF1LG_0RB0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD0LA_1RE0RD_1RF1RG_0LB0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6404_06 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LD_0RE1LG_1LF1RA_0RD---_0LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6404_07 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LD_0RE1LG_1LF1RA_0RD---_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6404_08 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LE_1LC0LF_1LC0LE_0RG1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_6404_09 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LE_1LC1RG_1LA0LC_1RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_6404_10 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LE_1LC1RG_1LA0LE_1RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6404_11 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LE_1LE0LF_1LC0LE_0RG1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_6404_12 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1LE_1LF0LC_1LB0RA_1LG0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1RE_1RF0RC_1RB0LA_1RG0LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_6404_13 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1LE_1LF0LC_1LB0RA_1LG1LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1RE_1RF0RC_1RB0LA_1RG1RF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6404_14 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RF_1LB0RE_1RF0LD_1RD1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
