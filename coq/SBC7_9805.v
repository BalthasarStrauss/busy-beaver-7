(* SBC7_9805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_00 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0LB_0LE1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_9805_01 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0LB_0LE1LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_02 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0LB_0LE1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_03 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0LF_0LE1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_04 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0LF_0LE1LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_05 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0RF_0LE1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_06 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_0LA0RF_0LE1LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_07 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_1RF0LA_0LE1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9805_08 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD0RB_1RE1RA_1RF0LA_0LE1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_9805_09 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD1LE_1LB1RB_1RA---_0LD0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RC_0LD1RE_1RB1LB_1LA---_0RD0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9805_10 : ~halts (TM_from_str "1RB1LF_0RC0LC_0RD1RG_0LE1LE_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9805_11 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LC1RD_0RF0RE_0RG1LF_0LA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9805_12 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LB_1RE0LA_---0RF_1LC0RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD0RB_1LE0RA_---0LF_1RC0LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9805_13 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LD_0RE---_1RG1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_9805_14 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LE_1LB0LF_0RF0LA_1RG---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
