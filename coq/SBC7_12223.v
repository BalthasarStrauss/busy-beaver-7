(* SBC7_12223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12223_00 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_1LA0RG_1RF1RB_1LD1LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_1RA0RD_1RA0LG_1LF1LB_1RD1RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12223_01 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_1LA1LB_1RF1RB_1LG1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_1RA0RD_1RA1RB_1LF1LB_1RG1LG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12223_02 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB0RA_0RF1LE_1RD0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12223_03 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD1RC_1RF1LE_0RF0LB_1RA1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_12223_04 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RB0LD_1LA1LF_1LF---_1RA0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12223_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD1LC_0LG0LE_0RA0RF_1LB---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12223_06 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD1LC_1RF0LB_0LB0LG_1RA---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12223_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD1LC_1RF0LB_0LB1RA_1RA---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12223_08 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RE1RD_0RB---_1RF0RC_1LA0LG_1LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12223_09 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RE1RD_0RB---_1RF0RC_1LA0LG_1RG1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12223_10 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RE1RD_1LB1LF_0RD0LD_0RA---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12223_11 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12223_12 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RF1LD_1RD0LE_0LB1LC_1RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12223_13 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RF1RD_1LB1LF_0RD0LD_0RA---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12223_14 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LA1LD_1RE0LC_1LB1RA_1LD---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.
