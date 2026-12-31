(* SBC7_11643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11643_00 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_0LA---_0LE1LF_0LB1LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_0RA---_0RE1RF_0RB1RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11643_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_0LA---_0LE1LF_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_0RA---_0RE1RF_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11643_02 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_0LA---_0LE1LF_0LB1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_0RA---_0RE1RF_0RB1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11643_03 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_0LA---_0LE1LF_0LB1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_0RA---_0RE1RF_0RB1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11643_04 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_1LA0RE_---0LF_0LD1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_1RA0LE_---0RF_0RD1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11643_05 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_1LA0RE_---0LF_0LD1LC_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_1RA0LE_---0RF_0RD1RC_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11643_06 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA---_0LE1LF_0LB1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA---_0RE1RF_0RB1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11643_07 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA1LF_0LD---_0LB1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA1RF_0RD---_0RB1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_08 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0LE_1LF---_0LA0RD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_09 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0RB_0LF---_0RB1LD_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_10 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0RB_1LF---_0RD0RB_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_11 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0RE_0LF0LC_0RB1RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_12 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0RE_1LF0LC_0RB0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_13 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0RF_0LE1RC_0RB0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11643_14 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0RF_1LD---_---0LE_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
