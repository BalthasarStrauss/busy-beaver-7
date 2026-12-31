(* SBC7_14890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14890_00 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RA_0LA1LF_0LC0RG_1RF1LA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_01 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_02 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_03 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_04 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_05 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14890_06 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_07 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_08 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_09 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD1LG_1RE0LE_0RF0LE_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_10 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD1LG_1RE0LE_0RF1LC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_11 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD1RG_1RE0LE_0RF0LE_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14890_12 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD1RG_1RE0LE_0RF1RC_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14890_13 : ~halts (TM_from_str "1RB0RE_0RC1RC_0RD0LF_1LE0RA_1LB---_0LG1LC_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14890_14 : ~halts (TM_from_str "1RB0RE_0RC1RC_0RD0LF_1LE0RA_1RF---_0LG1LC_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
