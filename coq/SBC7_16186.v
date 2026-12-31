(* SBC7_16186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_00 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1LA_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1RA_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_01 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA1LC_0LF---_1RC0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA1RC_0RF---_1LC0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_02 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD1RA_0LA0RF_0LA1RD_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_03 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD1RF_0LA0RA_0LF0LG_0RC0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD1LF_0RA0LA_0RF0RG_0LC0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_04 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD1RF_0LA0RG_0LA1RB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16186_05 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD0RE_0LD1LB_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD0LE_0RD1RB_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_06 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RA_1RE0RG_0LA0LF_0RC---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16186_07 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD1RF_0LE---_0LA0RF_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_16186_08 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LE_1LE1RC_1LF0RA_0LG---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RE_1RE1LC_1RF0LA_0RG---_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_09 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0LG_1LF---_1LC1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0RG_1RF---_1RC1LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_10 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_11 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_12 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_13 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RD_0LF0LG_0RG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LD_0RF0RG_0LG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16186_14 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RD_0LF1LG_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LD_0RF1RG_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
