(* SBC7_5241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5241_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_1RD0LF_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_1LD0RF_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5241_01 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_1RD0LF_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_1LD0RF_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5241_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LE_0RF0LA_0LA1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LE_0RF0LA_1LC1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_05 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_06 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_07 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_08 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_09 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_1LB1RD_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_10 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_1LB1RD_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_11 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_1LB1RD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_12 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_1LB1RD_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5241_13 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_0LE1LD_1RF1RB_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5241_14 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE1LD_1RF0LD_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
