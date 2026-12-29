(* SBC7_294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_294_00 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RD_0LE1RG_1RA1LF_0LE0RD_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_294_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_1LE0LG_1LA1LF_1RG1LF_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_294_02 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_1LE0RC_1LA1LF_1RG1LF_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_294_03 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_1LE0RC_1LA1RF_1RG1LF_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_294_04 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1LF_1LE0LG_1LB0RF_1RE0LA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1RF_1RE0RG_1RB0LF_1LE0RA_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_294_05 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1LG_0LE0RC_1LA0RF_0RB0LD_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1RG_0RE0LC_1RA0LF_0LB0RD_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_294_06 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1LG_0LE1RE_1LA0RF_0RB0LD_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1RG_0RE1LE_1RA0LF_0LB0RD_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_294_07 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RB_1RE1LF_1LD1RE_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LB_1LE1RF_1RD1LE_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_294_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RB_1RE1LF_1LD1RE_1LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LB_1LE1RF_1RD1LE_1RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_294_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0LA_0RF1LF_1LG0RB_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_294_10 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0LA_0RF1LF_1LG0RB_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_294_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RA_1RB0LF_0RG1LF_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_294_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RB_0RF1LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_294_13 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RB_0RF1LD_0LA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_294_14 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RB_0RF1RC_0LA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
