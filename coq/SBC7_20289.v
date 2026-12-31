(* SBC7_20289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_00 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LA1LD_1LE0LB_1RA0RC_0RE0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20289_01 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LE1LD_1LE---_1RF1LB_1LC0RA_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1RE1RD_1RE---_1LF1RB_1RC0LA_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20289_02 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LE1LD_1LE---_1RF1LB_1LC0RA_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1RE1RD_1RE---_1LF1RB_1RC0LA_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_03 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RA1LD_1LE0LB_1RA0RB_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_04 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RA1LD_1LE0LB_1RA0RB_0RE0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20289_05 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_1LB0RB_0LA0LB_0RD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LE1RD_1RB0LB_0RA0RB_0LD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20289_06 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RD1LC_0RB1LE_0RA0LB_0RE0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_20289_07 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RD1LC_1LF1LE_0RA0LB_0RE1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [1;1;0;1] [1;1;1;1] [1;1;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_20289_08 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RD1LC_1RA1LE_0RA0LB_0RE1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_09 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LB1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_10 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LB1LD_1LE0LG_1RA0RC_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20289_11 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_12 : ~halts (TM_from_str "1RB1RF_0LC1RB_0RG1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_13 : ~halts (TM_from_str "1RB1RF_0LC1RB_1LA1LD_1LE0LG_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20289_14 : ~halts (TM_from_str "1RB1RF_0LC1RB_1LA1LD_1LE0LG_1RA0RC_1RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
