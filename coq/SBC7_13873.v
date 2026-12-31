(* SBC7_13873.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13873) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_13873_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0RE0RA_1LD0LF_1LG1LG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G G A [1] [1] [0;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13873_01 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RD_1RE---_0RF1LG_1LD1RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13873_02 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RD_1RE0LA_0RF0RG_1LC1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13873_03 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RD_1RE0RG_0RF0LC_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_04 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_05 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LG1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_06 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_07 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_08 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE0RG_0RF0RG_1LC1RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_09 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE1LG_0RF---_1LC0LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_10 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_11 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_12 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_13 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RG_1RE0LE_0RF0LG_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13873_14 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
