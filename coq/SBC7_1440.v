(* SBC7_1440.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1440) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1440_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RG_0RB1LF_0RD---_0LA0LE_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1440_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RG_0RB1LF_0RD---_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1440_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RG_0RB1LF_0RD---_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1440_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1440_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1440_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1440_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0LB_1LB1RB_0LB1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD0RB_1RB1LB_0RB1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1440_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RG_1LB1LG_1LF0LE_1RG1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1LG_1RB1RG_1RF0RE_1LG1RA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=011100 d1a=01 *)
Lemma sbc7_1440_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD0LD_1LE0LA_1RF0LC_1RG0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [0;1;1;1;0;0] [0;0;1;0;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1440_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE---_1LA1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1440_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE---_1LF1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1440_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE---_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1440_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE---_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1440_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE---_1LF1LG_0LA0RG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1440_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE---_1LF1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
