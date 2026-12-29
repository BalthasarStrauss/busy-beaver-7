(* SBC7_3947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3947_00 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RG1RD_0RB1RE_1LA---_1LC1LA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3947_01 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RG1RD_0RB1RE_1LA---_1LC1LA_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_02 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RE0LD_0LA0RC_1LA1RG_1LC---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1LE0RD_0RA0LC_1RA1LG_1RC---_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG1LD_0LA1LE_1LF0RF_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1LG1RD_0RA1RE_1RF0LF_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3947_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG1RD_0RB1RE_1LA---_1LC1LA_1LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3947_05 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG1RD_0RB1RE_1LA---_1LC1LA_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3947_06 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG1RD_0RB1RE_1LA---_1LC1LA_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3947_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG1RD_0RB1RE_1LA---_1LC1LA_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_08 : ~halts (TM_from_str "1RB0LF_1LC---_---1RD_1LA0RE_1RD0RA_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_---1LD_1RA0LE_1LD0LA_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_09 : ~halts (TM_from_str "1RB0LF_1LC---_0LA0RD_1RE1LE_1RA0RF_0RC1LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3947_10 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1LD_1RE1LD_1RG1RF_0LG0RE_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3947_11 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1LD_1RE1LD_1RG1RF_1LC0RE_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_12 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_1LA0RE_1RD0RA_1LG0RA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RA1LD_1RA0LE_1LD0LA_1RG0LA_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_13 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_1LA0RE_1RD0RA_1LG1LC_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RA1LD_1RA0LE_1LD0LA_1RG1RC_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3947_14 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_1LA0RE_1RD0RA_1LG1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RA1LD_1RA0LE_1LD0LA_1RG1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
