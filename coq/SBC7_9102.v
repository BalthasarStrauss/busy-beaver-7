(* SBC7_9102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LE_0RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LE_0RA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LF_0RA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LF_0RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LF_0RA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LE_0LA1LE_0RA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LE_0LA1LE_0RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LE_0LA1LE_0RA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9102_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LE_0LA1LF_0RA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LE_0LA1LF_0RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9102_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LE_0LA1LF_0RA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9102_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0LF_0LA---_0LB0RF_0RA1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0RF_0RA---_0RB0LF_0LA1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9102_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0LF_0LA---_0LB1LD_0RA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0RF_0RA---_0RB1RD_0LA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9102_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0LF_0LA---_0LB1RF_0RA1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0RF_0RA---_0RB1LF_0LA1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9102_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0LF_0LA0RB_1LD0LF_0RA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0RF_0RA0LB_1RD0RF_0LA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
