(* SBC7_16454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16454_00 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LC1RD_0RE1RG_1LE1RB_0LA1LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16454_01 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RF_0LE---_1LB0LE_1LE0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LF_0RE---_1RB0RE_1RE0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16454_02 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RF_1LE---_1LB0LE_1LE0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LF_1RE---_1RB0RE_1RE0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16454_03 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1LG_1RE---_1LF0LB_1LG0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1RG_1LE---_1RF0RB_1RG0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16454_04 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RA_1RE1LB_0LD---_0LG0RC_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16454_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD1RG_1RE0LG_1LB---_0LD0RC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_16454_06 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0RA_0RE---_1LE0LA_1LG0LA_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0LA_0LE---_1RE0RA_1RG0RA_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F A [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_07 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD0LC_1RE1RG_0LA---_0LB0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_08 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD0RG_1LE0LE_0RA0RF_0LB0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_09 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD0RG_1LE1RB_0RA0RF_0LB0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_10 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1LE_1LE0LE_0RA0RF_0LB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_11 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_12 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RF_1RE1RG_0LA---_0LB0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_13 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RG_1LE0LE_0RA0RC_0LB0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16454_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_0LD1LG_0LA0RE_1LD---_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_0RD1RG_0RA0LE_1RD---_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
