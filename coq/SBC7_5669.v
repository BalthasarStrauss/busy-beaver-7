(* SBC7_5669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5669_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5669_01 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_0RE0RC_1RF0LG_0LE1RC_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5669_02 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RF_0RE1LF_1LF1RC_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5669_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RF_1RE0LF_0LD0RF_0RA1LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5669_04 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LB1RD_1LE0RB_0LF1RA_0LG0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5669_05 : ~halts (TM_from_str "1RB0RD_1RC0LA_1RD0LF_1LE0RG_0RD0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5669_06 : ~halts (TM_from_str "1RB0RD_1RC0LA_1RD0LF_1LE0RG_0RD0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=1 *)
Lemma sbc7_5669_07 : ~halts (TM_from_str "1RB0RD_1RC0LA_1RD1LD_1LE0LB_0LG0RF_0RD1RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5669_08 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA0LG_0RE1RD_1LF1LC_1LE---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RA0RG_0LE1LD_1RF1RC_1RE---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5669_09 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA0RF_1RF0LE_1LB0RD_1RE1LG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_5669_10 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD---_1LE0RE_0RG1LF_0LD0LG_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5669_11 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD---_1RE0RF_1LF1LE_1RA0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD---_1LE0LF_1RF1RE_1LA0RG_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_5669_12 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_1RF0LE_1RG1LB_0RE---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5669_13 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_1RG1LE_1LG0LF_0LD---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0RA_1LG1RE_1RG0RF_0RD---_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5669_14 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_1RG1LE_1LG0LF_0RE---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0RA_1LG1RE_1RG0RF_0LE---_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
