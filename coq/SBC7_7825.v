(* SBC7_7825.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7825) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7825_00 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RG_1LE0RB_0RA0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7825_01 : ~halts (TM_from_str "1RB1LC_1RC0LG_0LD0RB_0LA0RE_0RF0RE_1LC1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7825_02 : ~halts (TM_from_str "1RB1LC_1RC0LG_0LD0RB_0LA0RE_0RF1RC_1LC1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7825_03 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD0LE_1RE0RD_1LF1RC_1LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD0RE_1LE0LD_1RF1LC_1RA0RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7825_04 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7825_05 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0LG_1LF0RE_0LA0RD_1LE1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0RG_1RF0LE_0RA0LD_1RE1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7825_06 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RA_1LF0RE_0LA0RD_0LE0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0LA_1RF0LE_0RA0LD_0RE0LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7825_07 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD1RF_---0LE_1RB1LF_1LG1LB_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD1LF_---0RE_1LB1RF_1RG1RB_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7825_08 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_0LE0RE_1RA1RF_1LB---_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7825_09 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_0LE0RE_1RA1RF_1LG---_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7825_10 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_1LE0RE_1RA1RF_---1LB_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7825_11 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_1LE0RE_1RA1RF_---1LG_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7825_12 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_1RE0RF_0LF---_1RA1LB_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7825_13 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_1RE0RF_0LF---_1RA1LB_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7825_14 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RC_1RE0RF_0LF---_1RA1LG_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
