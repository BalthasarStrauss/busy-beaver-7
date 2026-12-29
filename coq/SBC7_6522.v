(* SBC7_6522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6522_00 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RF1LE_0RF0LB_1RA1RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6522_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LF1RD_0LE---_1RA1RC_0RG0LC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6522_02 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LF1RD_0LE---_1RA1RC_1RB0LC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6522_03 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LF1RD_0LE---_1RA1RC_1RB0LC_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6522_04 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LF1RD_0LE---_1RA1RC_1RG0LC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6522_05 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RA1RD_1LE0LF_0RD0LD_1LC0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6522_06 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1RD_1LE0LC_1RA0LF_1LC0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6522_07 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RC1LD_1RB0LE_1LF0RA_1LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LC1RD_1LB0RE_1RF0LA_1RD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6522_08 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RD1LC_1RG0LB_0LF---_0RG0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6522_09 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RE1LD_1RB0LD_1RF---_1LD1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6522_10 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF0LD_1LA---_1LC0RG_0LB0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LF0RD_1RA---_1RC0LG_0RB0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6522_11 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF0LD_1LA---_1LC0RG_0LB0LE_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LF0RD_1RA---_1RC0LG_0RB0RE_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6522_12 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF1LD_1RD0LE_0LB1LC_1RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6522_13 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF1RD_1LB1RC_0RF0LD_0RD0LG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6522_14 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RG0LD_1RE0LG_1LF1RC_---1LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.
