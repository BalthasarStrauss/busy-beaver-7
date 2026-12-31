(* SBC7_11945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11945_00 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RB_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11945_01 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RB_1RE1LD_1RA1LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11945_02 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RE_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11945_03 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RF_0LE---_1RB0LB_1LA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11945_04 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RF_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11945_05 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RF_1RE1LD_1RC1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11945_06 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LC_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11945_07 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB1LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11945_08 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11945_09 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD1RA_1LE1LD_1RC1RB_0LE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11945_10 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD---_1RE0RC_0LA1RB_1LG1RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11945_11 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0RB_1RE1RA_0LA1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11945_12 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11945_13 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11945_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
