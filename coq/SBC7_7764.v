(* SBC7_7764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7764_00 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RG_0LA---_1LD0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LG_0RA---_1RD0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_01 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE1RG_0LA---_0RD0LE_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE1LG_0RA---_0LD0RE_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7764_02 : ~halts (TM_from_str "1RB1LC_1LB1RC_0RD0LC_0RE0LE_1LF1LA_0LG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_03 : ~halts (TM_from_str "1RB1LC_1LB1RC_1LF0RD_1LE0RF_0LA0LG_0LA0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_1RF0LD_1RE0LF_0RA0RG_0RA0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7764_04 : ~halts (TM_from_str "1RB1LC_1LC---_0LD0RA_0LE0RB_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0RD0LA_0RE0LB_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_05 : ~halts (TM_from_str "1RB1LC_1LC---_0LD0RA_1RE0LA_0RF1LG_1RC1RD_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7764_06 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF0LB_1RD0RG_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_07 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_08 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7764_09 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_10 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF0LB_1RF1LC_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_11 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF1LC_1RD0LA_0LA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_12 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF1LC_1RD0LA_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7764_13 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF1LC_1RD0LA_1LE1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7764_14 : ~halts (TM_from_str "1RB1LC_1LC---_0LE1LD_0LC0LC_1RE1RF_0RG0RD_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
