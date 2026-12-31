(* SBC7_11424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11424_00 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0RB_1LE0LG_1RC0LF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RA0LB_1RE0RG_1LC0RF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11424_01 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0RB_1LE0LG_1RC0LF_1LD0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RA0LB_1RE0RG_1LC0RF_1RD0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11424_02 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0RB_1LE0LG_1RC0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RA0LB_1RE0RG_1LC0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11424_03 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0RF_1LA1LE_---0LF_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11424_04 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0LE_1RF1LE_0LC1RC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11424_05 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RE_1LE1LG_0RF0RG_---1LC_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11424_06 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RF_0LE1LE_1LA0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11424_07 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1LF_0RA1RF_1LA0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11424_08 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1LF_0RD1RF_1LA0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11424_09 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1LF_1LA0RF_1LA0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11424_10 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1LF_1LA1RF_1LA0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11424_11 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1RE_0LA0LF_0RE1LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11424_12 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1RE_0LA0LF_1RB1LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11424_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_1LE1RE_0LA0LF_1RB1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11424_14 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0RB_1LF1LE_0RC0LD_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_1RA0LB_1RF1RE_0LC0RD_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
