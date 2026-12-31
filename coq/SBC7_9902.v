(* SBC7_9902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_00 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD1RA_1RE0RG_1RF---_0LA1RD_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_9902_01 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD1RG_1RE0LA_0LA0RB_0LA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_9902_02 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD1RG_1RE0LA_0LD0RB_0LA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9902_03 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LD0RF_0LD0RE_0LA0LG_1LG1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RB_1RD0LF_0RD0LE_0RA0RG_1RG1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_0RE0RG_0LF---_0LA0LB_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_05 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_0RE0RG_0LF---_0LA0LB_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_06 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_0RE0RG_0LF---_0LA0LB_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_07 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_0RE0RG_0LF---_0LA1RD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_08 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_0RE0RG_0LF---_0LA1RD_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_09 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_1RE0RG_0LA---_0LA0LB_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_10 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_1RE0RG_0LA---_0LA0LB_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_11 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_1RE0RG_0LA---_0LA1RD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_12 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_1RE0RG_0LA---_0LA1RD_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_13 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_1RE0RG_0LB---_0LA0LB_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9902_14 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RA_1RE0RG_0LB---_0LA1RD_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
