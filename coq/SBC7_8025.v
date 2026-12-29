(* SBC7_8025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA0LG_0RF0LD_1RA0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA0RG_0RF0LD_1RA0RB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1LA_0RF0LG_1RC0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1LA_0RF0LG_1RC0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1LA_0RF0RG_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8025_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1LD_0RF1RB_0RG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1RB_0RF0LG_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1RF_0LD---_0RG1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8025_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA1RF_0LD---_0RG1LG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8025_09 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD---_1RE1RG_0LA1LB_0LA0RA_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8025_10 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RF_0LF---_0LA0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LF_0RF---_0RA0RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_8025_11 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RF_1LE1RG_0LF---_0LG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_8025_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD0RA_0LE---_0RA0LF_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD0LA_0RE---_0LA0RF_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8025_13 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD0RD_0LE---_0RA0LF_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD0LD_0RE---_0LA0RF_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8025_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1LE_0LA0RB_0RF---_0LB1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
