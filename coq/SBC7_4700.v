(* SBC7_4700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4700_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF1LF_1RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF1RF_1LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4700_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF1LF_1RA---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF1RF_1LA---_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4700_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4700_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB1LF_1RC1RC_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1RE0RD_1RB1RF_1LC1LC_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4700_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1RD_---0RB_1RA1RF_0RD1LB_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4700_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_0RE0RC_1LD0LF_1LB---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_0LE0LC_1RD0RF_1RB---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=1 *)
Lemma sbc7_4700_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1LE---_0LF0LG_0RB0RC_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_4700_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1LE---_1LF0LG_0RB0RA_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4700_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE0RC_0LF1LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE0LC_0RF1RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4700_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA1LD_0RE1LE_0LA0LF_1LB---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA1RD_0LE1RE_0RA0RF_1RB---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4700_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0LA1RE_1LF0LG_0RD1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4700_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0LA1RE_1LF1RA_0RD1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4700_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0LA1RE_1RF1RA_0RD0LD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4700_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0LA1RE_1RF1RA_0RD1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4700_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_1LE1LE_0LC1LF_1RA0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD0RB_1RE1RE_0RC1RF_1LA0RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
