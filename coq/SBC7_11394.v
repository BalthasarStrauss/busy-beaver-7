(* SBC7_11394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11394_00 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LD0RF_1RA0LE_1LA1LC_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11394_01 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LD0RF_1RA0LE_1LG1LC_0RA0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11394_02 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LD0RF_1RA0LE_1LG1LC_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11394_03 : ~halts (TM_from_str "1RB1RD_1RC0LA_1RD1LC_1LE1RG_1RA0LF_---1LB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11394_04 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD---_0RF0LE_1RG1LF_0LE0RG_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11394_05 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11394_06 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11394_07 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11394_08 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11394_09 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1010 d1a=- *)
Lemma sbc7_11394_10 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD0RA_0RF0LE_1LB1LE_---1RG_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RB_1RD0LA_0LF0RE_1RB1RE_---1LG_1LC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11394_11 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD0RE_1RG1LB_1RF1RF_0RC0LE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11394_12 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD0RE_1RG1LB_1RF1RF_0RC0RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11394_13 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD0RE_1RG1LB_1RF1RF_1LE0RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11394_14 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0LE_1RE1LB_0RF1RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
