(* SBC7_19077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_19077_00 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LD1LC_0LE0LE_0LF0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1RD1RC_0RE0RE_0RF0RA_1LG0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_19077_01 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LD1LC_0LE0RB_0LF0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1RD1RC_0RE0LB_0RF0RA_1LG0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19077_02 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LB0LE_0RA1LG_0LC1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RB0RE_0LA1RG_0RC1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19077_03 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1RD_0RE0LC_1LF1RA_0LG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19077_04 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD0RB_0LE1RA_1LA1LB_1LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19077_05 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD0RC_0LE1RA_1LA1LB_1LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19077_06 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LD_0LE1RA_1LA1LB_1LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19077_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1RC_0RA0LE_1RF1LG_0LG---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19077_08 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RB1LD_0LE1RA_1LA1LB_1LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19077_09 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD0RB_1RE1RG_1LA0LE_1LE1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19077_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD1LC_0LG0RE_1RA1LB_1RE0LA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19077_11 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD1LC_0RG0RE_1RA1LB_1RE0LA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19077_12 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RF0LD_1RE0LF_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19077_13 : ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1LA0LF_1RD1RD_1LB1RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19077_14 : ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1LA0LF_1RD1RD_1LB1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.
