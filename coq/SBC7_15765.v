(* SBC7_15765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15765_00 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0LA_1LE0LE_1RF1RB_0RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_01 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0RD_0LE0RG_0RF1LE_1LG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_---0LD_0RE0LG_0LF1RE_1RG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_02 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0RD_0LE1RE_0RF0LG_1LG0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_---0LD_0RE1LE_0LF0RG_1RG0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15765_03 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0RD_0LE1RF_0RF0LG_1LG1LC_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_---0LD_0RE1LF_0LF0RG_1RG1RC_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_04 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0RD_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_---0LD_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_05 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LF0RD_0LE1RB_0RF0LG_1LG1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RF0LD_0RE1LB_0LF0RG_1RG1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_06 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LG0RD_1LE0RE_0LA0RF_0LA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RG0LD_1RE0LE_0RA0LF_0RA0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_07 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RD0LB_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0LD0RB_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15765_08 : ~halts (TM_from_str "1RB1LD_1LB1RC_1LA1RC_0RE0LA_1RG0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_1RA1LC_0LE0RA_1LG0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15765_09 : ~halts (TM_from_str "1RB1LD_1LB1RC_1LF0RD_0LE0RF_0RC0LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_1RF0LD_0RE0LF_0LC0RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_10 : ~halts (TM_from_str "1RB1LD_1LB1RC_1LF0RD_0LE1RB_0RC0LF_0LA1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_1RF0LD_0RE1LB_0LC0RF_0RA1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15765_11 : ~halts (TM_from_str "1RB1LD_1LC---_0LA1RD_1LE0LE_1RF1RC_0RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_12 : ~halts (TM_from_str "1RB1LD_1LC---_0RC0LD_1RE1LF_0RF0LC_0LA0RG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0LC0RD_1LE1RF_0LF0RC_0RA0LG_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15765_13 : ~halts (TM_from_str "1RB1LD_1LC---_0RD1RA_0LG0RE_0RF0LF_1LD1RC_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15765_14 : ~halts (TM_from_str "1RB1LD_1LC---_1LA0RA_1LE0LA_1RF0LG_1RC1RE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RA0LA_1RE0RA_1LF0RG_1LC1LE_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
