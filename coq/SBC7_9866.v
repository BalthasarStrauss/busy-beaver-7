(* SBC7_9866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9866_00 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RC_1LE0LG_0LD0LF_0LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LC_1RE0RG_0RD0RF_0RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=011 *)
Lemma sbc7_9866_01 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RF_0LE0RD_0LF1LC_1RA0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_9866_02 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0LA_0RE0RD_1LF1RC_0LG---_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9866_03 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_1RA1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_1LA1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9866_04 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_1RE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_1LE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9866_05 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_1RE1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_1LE1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_9866_06 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RF_0RE0RD_1LF1RC_0LG---_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF0LG_0LA0LE_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF0LG_0LA0LE_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF0LG_0LA0LE_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF0LG_0LA0LE_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF0LG_0LA0LE_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF0LG_0LA0LE_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF1LG_0LA0LE_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9866_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1RE---_1RF1LG_0LA0LE_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
