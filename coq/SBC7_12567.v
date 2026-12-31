(* SBC7_12567.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12567) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12567_00 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD1RA_1RF0LE_---1LD_1RA1LF_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12567_01 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD1RE_1RF1LC_---1LD_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12567_02 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD1RE_1RF1LC_---1LD_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_12567_03 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LB0LD_0RA1LE_1RF1LC_0RA0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12567_04 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_0LF0RE_0RA0LC_1RE1LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12567_05 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_0LF0RE_0RA0LC_1RE1LD_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12567_06 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_0LF0RE_0RA0LC_1RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12567_07 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_0LF0RE_0RA0LC_1RE1RC_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12567_08 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_1LF0RE_0RA0LC_1RG0RE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12567_09 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_1RE0LD_0RC0LF_1RA1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12567_10 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_1RE0LD_1LF0LF_1RA1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12567_11 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RA_1LF0LE_0LC0LD_0RB0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LC_1RD0LA_1RF0RE_0RC0RD_0LB0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12567_12 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RA_1LF0LE_0LC0LD_0RB0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LC_1RD0LA_1RF0RE_0RC0RD_0LB0RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12567_13 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RA_1LF0RE_---0RC_1RC0LG_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12567_14 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RA_1LF0RE_1LG0RC_1RC0LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
