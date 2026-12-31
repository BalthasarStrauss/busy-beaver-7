(* SBC7_12442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12442_00 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LE_1LE0RF_1LC0LE_1RA0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12442_01 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LE_1LE0RF_1LC0LE_1RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_02 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_1LE0RE_0RA0LF_0LD0LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_03 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_04 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12442_05 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_1RE0RD_1LC0RA_1LC0LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12442_06 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_1RE0RD_1LF0RA_1LC0LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_07 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD1LB_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_08 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD1RB_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_09 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD1RD_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12442_10 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD1RD_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12442_11 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD---_0LE1LD_1RF1RG_1RA0RA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12442_12 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RC_0RE0LE_1LF0RC_1LG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1LC_0LE0RE_1RF0LC_1RG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12442_13 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RC_1LF0LE_0RC0RE_1LG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1LC_1RF0RE_0LC0LE_1RG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12442_14 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RC_1LF0LE_1LD0RE_1LB0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1LC_1RF0RE_1RD0LE_1RB0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
