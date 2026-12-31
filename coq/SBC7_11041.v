(* SBC7_11041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11041_00 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF1RD_0LE---_1RG1LF_0LE0RG_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11041_01 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF1RD_0RB---_1RG1LF_0LE0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11041_02 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF1RD_0RB---_1RG1LF_0LE0RG_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_03 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG1LD_1RF0LB_0LC1LD_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_04 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG1LD_1RF0LB_0LC1LD_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_05 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG1LD_1RF0LB_0RF1LD_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_06 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG1LD_1RF0LB_0RF1LD_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11041_07 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG1RD_0LE0LF_1RF1LD_0RA---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11041_08 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LA1LD_---0LB_1LC0RF_1RG1LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RE_1RA1RD_---0RB_1RC0LF_1LG1RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11041_09 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LE0RD_1LE1RA_0LA0RF_0RG0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_10 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LG0RD_1LA---_0RG1LF_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_11 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LG1LD_1RG0LB_0RG1RF_0LC---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_12 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LG1RD_0LB---_0RG1LF_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11041_13 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LG1RD_0LE---_0RG1LF_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=- *)
Lemma sbc7_11041_14 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RA1RD_0RB0RA_---1LF_1LG0LE_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
