(* SBC7_8475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8475_00 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RF1LD_1RA1RE_0RG0LC_0RD---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_8475_01 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0LD_1LE0RE_1RF1LB_---0RB_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0RD_1RE0LE_1LF1RB_---0LB_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8475_02 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LF1LA_1LC1RG_1RF0LB_---1LC_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8475_03 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LG1LA_1LC1RF_1LA0LB_0RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_8475_04 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LG1LA_1LC1RF_1RD0LB_0RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8475_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LG1LA_1LC1RF_1RE0LB_0RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8475_06 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RF1RD_0RE0LF_1LF0RB_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_0LF1LD_0LE0RF_1RF0LB_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8475_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_0RB1RF_0LC1RD_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8475_08 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_0RB1RF_0LC1RD_0RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8475_09 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_0RE1RF_0LC1RD_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8475_10 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_0RE1RF_0LC1RD_0RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8475_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_1LE0RF_1RC0LE_0RG0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8475_12 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_1LE0RF_1RC0LE_0RG0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8475_13 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_1LE0RF_1RC0LE_0RG0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8475_14 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RB_1LE0RF_1RC0LE_0RG0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
