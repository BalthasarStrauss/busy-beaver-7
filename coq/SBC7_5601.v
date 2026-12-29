(* SBC7_5601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5601_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0RD_0RF0LE_1LB1RD_1RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5601_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD1LC_0RF1LE_1RF0LC_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5601_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD1LC_0RF1LE_1RF0LC_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=110110 d1a=- *)
Lemma sbc7_5601_03 : ~halts (TM_from_str "1RB0RD_1LC0LC_0LD1LB_1RE0LA_0RF1RC_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RC_0RD1RB_1LE0RA_0LF1LC_0LG1LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5601_04 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LA1RD_0RG0LE_1LG0LF_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RC_1RA1LD_0LG0RE_1RG0RF_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5601_05 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LD1LD_1RE0LB_1RF0RE_1RA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5601_06 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LD1LD_1RE0LB_1RF0RE_1RA0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5601_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_---0LD_0LE1RF_1RF1LG_0RA0LB_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_---0RD_0RE1LF_1LF1RG_0LA0RB_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5601_08 : ~halts (TM_from_str "1RB0RD_1LC0LD_---0LD_0LE1RF_1RF1LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_---0RD_0RE1LF_1LF1RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5601_09 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LE0RD_0RF1LC_1RF0LB_1RG---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5601_10 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LE0RD_0RF1LC_1RF0LB_1RG---_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5601_11 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LE0RD_0RF1LC_1RF0LB_1RG---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5601_12 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LF1RA_1RE0RA_1LE0LB_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5601_13 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LF1RA_1RE0RA_1LE0LB_1RA1LG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5601_14 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RE0RD_0RE1RD_1LF1RG_0LB---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
