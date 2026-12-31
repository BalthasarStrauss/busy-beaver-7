(* SBC7_13972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13972_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA0RF_1LB---_0LG0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA0LF_1RB---_0RG0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13972_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA0RF_1LB---_0LG0LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA0LF_1RB---_0RG0RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13972_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA1RF_1LB---_0LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA1LF_1RB---_0RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13972_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA1RF_1LB---_0LG0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA1LF_1RB---_0RG0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13972_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA1RF_1LB---_0LG0LA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA1LF_1RB---_0RG0RA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13972_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA0RG_1RA0LB_0RD0RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13972_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_1LA---_0RF0LG_0LA0RB_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13972_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RF_0LA---_0RC1RD_1RB0RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13972_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RF_0LA0RG_0RC1LA_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13972_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13972_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LF_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13972_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_1LE0RF_1LB1LF_0LD0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LG_1RE0LF_1RB1RF_0RD0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13972_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_1LE1LE_1LB1LF_0LD0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LG_1RE1RE_1RB1RF_0RD0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13972_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RA_1LA0RG_1LF1RG_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LA_1RA0LG_1RF1LG_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13972_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_1LE1LF_0LB1LE_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_1RE1RF_0RB1RE_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B A [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.
