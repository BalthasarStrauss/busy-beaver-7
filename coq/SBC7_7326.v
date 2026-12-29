(* SBC7_7326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7326_00 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LE1RD_1LE0RB_---1LF_1RE0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RE1LD_1RE0LB_---1RF_1LE0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7326_01 : ~halts (TM_from_str "1RB1LB_1LC1RB_1LF1RD_0LA0RE_0RC0RB_0LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_1RF1LD_0RA0LE_0LC0LB_0RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7326_02 : ~halts (TM_from_str "1RB1LB_1LC1RB_1RA0RD_---0RE_1RF0LF_0LG0RC_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7326_03 : ~halts (TM_from_str "1RB1LB_1LC1RC_---0LD_1RE1LC_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7326_04 : ~halts (TM_from_str "1RB1LB_1LC1RC_0LE0RD_1RA0RB_0LD1LF_0LG1LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7326_05 : ~halts (TM_from_str "1RB1LB_1LC1RC_0LE0RD_1RA0RB_0LD1LF_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7326_06 : ~halts (TM_from_str "1RB1LB_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7326_07 : ~halts (TM_from_str "1RB1LB_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7326_08 : ~halts (TM_from_str "1RB1LB_1LC1RD_---1RB_0RE0LG_1RF0RA_1LD1RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7326_09 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LE0LD_0RE0RG_0LF0LA_1LA---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LD_0RE0RD_0LE0LG_0RF0RA_1RA---_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7326_10 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LE1RA_0RG0LE_1RF1LC_0RB---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_7326_11 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LF0RB_1RE0LG_0RB0RA_1LA0LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_7326_12 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RE0RB_1RE0LF_1LA0RG_1LD0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7326_13 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RE1RA_---0LA_0RG0LF_1RE0RC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7326_14 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RE1RD_---0LA_0RG0LF_1RE0RC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
