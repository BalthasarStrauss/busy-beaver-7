(* SBC7_14164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14164_00 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0LE_1RE0RC_1LA1RB_1LB1RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=00 d1=10 d1a=11 *)
Lemma sbc7_14164_01 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LB1LD_1RE---_1RA0RF_1LC0RE_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [1] [0] [0;0] [1;0] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14164_02 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LB1RD_1LE0RA_1LC1RF_0LD1LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RB1LD_1RE0LA_1RC1LF_0RD1RF_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14164_03 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LB1RD_1LE0RA_1LC1RF_0LD1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RB1LD_1RE0LA_1RC1LF_0RD1RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14164_04 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LB1RD_1RE0RA_0LF---_0LD1LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RB1LD_1LE0LA_0RF---_0RD1RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_14164_05 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LB1RD_1RE0RA_1LF---_0LD1LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RB1LD_1LE0LA_1RF---_0RD1RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14164_06 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD0LA_0RD1RE_1LA0RB_1LC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14164_07 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD0LA_0RD1RE_1LA0RB_1LC0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14164_08 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD0LA_0RD1RE_1LA0RB_1LC0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14164_09 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1LA_1RE1LD_1LA0RD_1LC0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RD1RA_1LE1RD_1RA0LD_1RC0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14164_10 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14164_11 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RE0LA_0RB1LD_1RC0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14164_12 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RD_0LE0RB_0RA1LF_1RD1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RD1LD_0RE0LB_0LA1RF_1LD1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14164_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RD_0LE0RB_1LF0RD_1RD1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RD1LD_0RE0LB_1RF0LD_1LD1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14164_14 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RD_0LE0RB_1LF1LF_1RD1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RD1LD_0RE0LB_1RF1RF_1LD1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
