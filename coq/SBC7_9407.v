(* SBC7_9407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_00 : ~halts (TM_from_str "1RB1LE_0RC1RC_0LD1RF_1LE0LD_0LA1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9407_01 : ~halts (TM_from_str "1RB1LE_0RC1RC_0LD1RG_1LE0LB_0LA1RF_0RB0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_02 : ~halts (TM_from_str "1RB1LE_0RC1RC_0LD1RG_1LE0LD_0LA1RF_0RB0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_9407_03 : ~halts (TM_from_str "1RB1LE_0RC1RC_0RD1LG_1LE1RB_0LF---_1LC0LA_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_9407_04 : ~halts (TM_from_str "1RB1LE_0RC1RC_0RD1RB_1LD1LA_0LA0LF_0RB0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_0LD1LB_1RD1RA_0RA0RF_0LB0RG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_9407_05 : ~halts (TM_from_str "1RB1LE_0RC1RC_0RD1RB_1LD1LA_0LA0LF_1RB0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_0LD1LB_1RD1RA_0RA0RF_1LB0RG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9407_06 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0LG_0LA0RE_0LF0RC_1LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0RG_0RA0LE_0RF0LC_1RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9407_07 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0LG_0LA1LG_0LF---_1LC0LD_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0RG_0RA1RG_0RF---_1RC0RD_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_08 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RD_0LF0LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LD_0RF0RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_09 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RD_0LF1LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LD_0RF1RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_10 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RE_0LF0RG_1LA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LE_0RF0LG_1RA0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_11 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RE_0LF0RG_1LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LE_0RF0LG_1RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_12 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RF_0LB0LF_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LF_0RB0RF_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9407_13 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RF_0LB1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LF_0RB1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9407_14 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RF_0LB1LF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LF_0RB1RF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
