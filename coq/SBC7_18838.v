(* SBC7_18838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18838_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_1LB0LC_1RF1LA_1LA1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1LB0RD_1RB0RC_1LF1RA_1RA1LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18838_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_1LB0LC_1RF1LA_1LB1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1LB0RD_1RB0RC_1LF1RA_1RB1LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18838_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD1LD_0LB0LB_0RF0RG_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18838_03 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD1LD_1RC0LB_0RF0RG_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18838_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RF1LD_1RD1LE_0RG0LB_---0RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=111101 d1a=111 *)
Lemma sbc7_18838_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RF1LD_1RD1LE_0RG0LB_---1RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18838_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_1LE1LE_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_---0RD_1RE1RE_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18838_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RC0LD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18838_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RE0LD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18838_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF0LD_0LE1RC_1RF1LC_0RA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18838_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF0LD_0LE1RC_1RF1LC_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18838_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LA1RD_---1LE_0RG0LB_0RE0RA_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18838_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0RC_0LE0RA_0RA1LG_1RD0RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18838_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1RD_0RE1LE_0LF0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18838_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RA0LD_0LE1LC_1RC1RG_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
