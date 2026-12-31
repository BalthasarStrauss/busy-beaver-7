(* SBC7_16462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16462_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_1RG0RC_0LA0RE_0LB0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_1LG0LC_0RA0LE_0RB0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16462_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_1RG0RC_0LA0RE_0LB0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_1LG0LC_0RA0LE_0RB0RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16462_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD---_1LB1RF_0LA1RE_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16462_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD---_1LE0RE_0RA0LD_0LG0RD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B E [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16462_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1LB_0RC0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16462_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1RE_0RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16462_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1RE_0RC0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16462_07 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16462_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LA_1LE1RB_0LB0RG_0RD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16462_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_0LE0RB_1LA---_1LG1LC_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_0RE0LB_1RA---_1RG1RC_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16462_10 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1LA_1LE1RB_0LB0RG_0RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16462_11 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RB_0LE1LB_1LB1LA_1LG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0LB_0RE1RB_1RB1RA_1RG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16462_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RB_1RE1RD_1LA---_1LB1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0LB_1LE1LD_1RA---_1RB1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16462_13 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RG_1RE1LC_1LA---_1LB1LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0LG_1LE1RC_1RA---_1RB1RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16462_14 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1LE1RE_0RG0LA_---0LA_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
