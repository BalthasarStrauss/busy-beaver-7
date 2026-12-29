(* SBC7_5718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5718_00 : ~halts (TM_from_str "1RB0RE_0LC---_0LD1LC_1RE1RB_0RF0LA_1RA1RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5718_01 : ~halts (TM_from_str "1RB0RE_0LC---_0LF0LD_0RE0LB_1LB1RG_1RG1LE_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_0RF0RD_0LE0RB_1RB1LG_1LG1RE_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5718_02 : ~halts (TM_from_str "1RB0RE_0LC---_0LG1LD_1RC0RA_0RF0LD_1LC1RG_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_03 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA0LG_1RF0LA_1RA0RC_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_04 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA1LG_1RF0LA_1RA0RC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_05 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA1LG_1RF0LA_1RA0RC_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_06 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA1LG_1RF0LA_1RA0RC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_07 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA1LG_1RF0LA_1RA0RC_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_08 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA1LG_1RF1LG_1RA0RC_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_09 : ~halts (TM_from_str "1RB0RE_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_10 : ~halts (TM_from_str "1RB0RE_0LC---_0RD0RB_0LE0RG_1LF0RC_1RD0LA_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_11 : ~halts (TM_from_str "1RB0RE_0LC---_0RD0RB_0LE0RG_1LF0RC_1RD0LA_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5718_12 : ~halts (TM_from_str "1RB0RE_0LC---_0RD0RB_0LE0RG_1LF0RC_1RD0LA_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5718_13 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0LD_0RE0LF_1LB1RC_1LG0RD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5718_14 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0LD_1LE1LD_1RA1RC_1RE0RG_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
