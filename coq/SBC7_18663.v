(* SBC7_18663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18663_00 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD0LG_1RE1RA_1LC1RF_0RD0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18663_01 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD0LG_1RE1RA_1LC1RF_1RD0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18663_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_0LE0RE_1RF0LA_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18663_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_0LE0RE_1RF0LA_0RG1LD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RA_0RD1LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD1LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD1LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD1LE_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18663_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD1LE_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_10 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD1LE_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18663_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RG1LE_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18663_12 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1RE0RA_1LA0LB_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1LE0LA_1RA0RB_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18663_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1RE0RA_1LA0RB_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1LE0LA_1RA0LB_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18663_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0LC_1LE1RF_0LA0RA_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
