(* SBC7_12049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12049_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE1LD_0LC1LD_0RA0LB_0RG1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12049_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE1LD_0LC1LD_0RA0RG_0RB1RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12049_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE1LD_1LC1RG_0RD0RA_1RE0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12049_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF1LD_0RD0LE_0RF---_0LB0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_12049_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1LE0LB_1RA1LE_1RG1RG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12049_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1LE0RG_1RA0LB_1RF0RE_1LG1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12049_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LB_1LE1RG_0RA0LB_1RG---_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12049_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1LE1LA_0LF0LG_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1RE1RA_0RF0RG_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12049_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1LE1LA_0RD0LG_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1RE1RA_0LD0RG_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12049_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1LE1LA_1RB0LG_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1RE1RA_1LB0RG_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_12049_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1LE1LE_1RB0LG_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1RE1RE_1LB0RG_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12049_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LD_0LE---_1LF1LG_0RA1LG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RD_0RE---_1RF1RG_0LA1RG_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12049_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LD_1LE0LD_1RA0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_12049_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LD_1LE0LG_1RA0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_12049_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LD_1LE1LG_1RA0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.
