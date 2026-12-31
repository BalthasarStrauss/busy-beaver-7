(* SBC7_20227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20227_00 : ~halts (TM_from_str "1RB1RE_0RC1LG_1RD0LG_0LE1RA_---0LF_1LC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20227_01 : ~halts (TM_from_str "1RB1RE_0RC1LG_1RD1RA_1LC0RE_0RF0LB_1LD1RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20227_02 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_1LG0LE_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_1RG0RE_0LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20227_03 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD---_1LE0RE_0RF0LE_1LC1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20227_04 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD---_1LE1RE_0RG0LF_1LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20227_05 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0RB_0LA0LE_1RF1LG_0LD---_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20227_06 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20227_07 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20227_08 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20227_09 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD1RG_1LA1RF_---0LD_1LE0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20227_10 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD1RG_1LA1RF_---0LD_1LE0RC_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20227_11 : ~halts (TM_from_str "1RB1RE_0RC1RD_0LD---_1LE1LF_1RF0LD_0LB0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_20227_12 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0RF_0RE0RA_1LC0LE_0RG0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [0;0;1] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20227_13 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD0LG_1LA1LF_0LC0LD_1LE0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD0RG_1RA1RF_0RC0RD_1RE0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20227_14 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RG_0LA---_0LF0RB_0RD0LB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
