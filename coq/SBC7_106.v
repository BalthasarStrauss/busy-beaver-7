(* SBC7_106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_106_00 : ~halts (TM_from_str "1RB---_1LC1LE_1RF0RD_0RF1LA_0RE0LB_1LC0RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_106_01 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_0RE0LG_0RF0RG_1LG1RE_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_0LE0RG_0LF0LG_1RG1LE_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_106_02 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0RD_1RE1LD_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0LD_1LE1RD_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_106_03 : ~halts (TM_from_str "1RB---_1LC1LF_0RA0LD_0LE0RE_1RC1LG_1RE0RG_0LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_106_04 : ~halts (TM_from_str "1RB---_1LC1LF_0RE1LD_0LB0RF_1LA1RC_0LG0RC_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LE1RD_0RB0LF_1RA1LC_0RG0LC_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_106_05 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RE0RE_1RF1LF_0RG0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_106_06 : ~halts (TM_from_str "1RB---_1LC1LF_1RF1RD_0RF1LE_1RA0LB_0RE0RG_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_106_07 : ~halts (TM_from_str "1RB---_1LC1LF_1RF1RD_1LF1LE_1RA0LB_0RE0RG_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_106_08 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1LC_0RE0LB_0LF1RG_1RA0RF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD1RC_0LE0RB_0RF1LG_1LA0LF_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_106_09 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1LC_1LE0LB_0LF1RF_1RA0RE_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD1RC_1RE0RB_0RF1LF_1LA0LE_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_106_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RE1RD_1LF1LA_0LB0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LE1LD_1RF1RA_0RB0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_106_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_1RB0RF_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_106_12 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF1RA_0RD1RF_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_106_13 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF0RE_1RF0LD_1RB0RA_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_106_14 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LG1RE_1RF1RA_0RD0LD_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
