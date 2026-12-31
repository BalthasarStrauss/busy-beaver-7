(* SBC7_17165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17165_00 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE0RE_1LA0RF_1LA0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA---_1RE0LE_1RA0LF_1RA0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17165_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE1LE_0RA0LC_0RG0LF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17165_02 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE1LE_0RA0LF_0RG0LF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17165_03 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE1LE_0RA1LC_0RG0LF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17165_04 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE1LE_0RA1RC_0RG0LF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17165_05 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE1RF_0RA0LC_0RG0LF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17165_06 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA---_1LE1RF_0RA1RC_0RG0LF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17165_07 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA0LF_1LE0RE_1LA0RC_0LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA0RF_1RE0LE_1RA0LC_0RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17165_08 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA0RC_1LE1LB_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA0LC_1RE1RB_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17165_09 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LB0LD_1LE1RG_1LA0LE_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RB0RD_1RE1LG_1RA0RE_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17165_10 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD---_1LE1RG_1LA0RF_0RD0LF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17165_11 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD---_1LE1RG_1LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17165_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RE_0LE---_1RG0LF_0RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17165_13 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17165_14 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RC_0RD0LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
