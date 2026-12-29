(* SBC7_617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_617_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RB0RE_1RF1RD_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_617_01 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RB1RE_0RF0LF_0RD0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1LB1LE_0LF0RF_0LD0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_617_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RD_1RF0RB_0RA0LB_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_617_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RD_1RF0RB_0RA0LF_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_617_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RD_1RF0RB_0RA0LF_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_617_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RD_1RF0RB_0RA0LF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_617_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE1RE_0RF0RE_0RG0RC_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_617_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LD_1LB0RE_0RF0RE_0LA1LC_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RD_1RB0LE_0LF0LE_0RA1RC_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_617_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0RC_1RE1RC_1LF1RB_1RD0LB_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_617_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0RC_1RE1RF_1LF1RB_1RD0LB_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_617_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LC_0RF1RE_1RD0RD_1RG1LA_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_617_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LC_0RF1RE_1RD0RD_1RG1LA_1LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_617_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LC_1RF1RE_1RC0RD_0RG1LB_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_617_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_0RE1RG_0LF0RA_1LC0RD_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_617_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RC_0RA0RF_0LD0RC_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LC_0LA0LF_0RD0LC_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
