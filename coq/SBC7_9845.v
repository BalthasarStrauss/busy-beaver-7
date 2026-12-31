(* SBC7_9845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0RE_1RC0RB_0LA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0RE_1RC0RB_0LA1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0RG_1RC0RB_0LA0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_03 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0RG_1RC0RB_0LA0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0RG_1RC0RB_0LA0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9845_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE1RE_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE1RG_1RC0RB_0LA0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE1RG_1RC0RB_0LA0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_1LC0RE_1RC0RB_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_09 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_1LC0RE_1RC0RB_0LA0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_1LC0RE_1RC0RB_0LA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9845_11 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_1LC0RE_1RC0RB_0LA1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9845_12 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_1LC0RE_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9845_13 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9845_14 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
