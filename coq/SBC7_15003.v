(* SBC7_15003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_00 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD1RA_0LE1LG_1RB1LD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_01 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD1RA_0LE1RA_1RB1LD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_02 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD1RA_0LE1RB_1RF1LD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_03 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD1RE_0LE1RA_1RB1LD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_04 : ~halts (TM_from_str "1RB0RF_0RC1LB_1RD1RA_1RE1LE_0LA1RG_1LC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15003_05 : ~halts (TM_from_str "1RB0RF_0RC1LC_0LD1RG_0LE0RF_1RE1RC_1LC1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15003_06 : ~halts (TM_from_str "1RB0RF_0RC1LC_1RD0LA_1LD1LE_1LF1LA_1RG0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_1LD0RA_1RD1RE_1RF1RA_1LG0RE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15003_07 : ~halts (TM_from_str "1RB0RF_0RC1LD_0RD---_0LE1RG_1LF0LF_0LB0RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15003_08 : ~halts (TM_from_str "1RB0RF_0RC1LD_0RD---_0LE1RG_1LF0LG_0LB0RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15003_09 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA0RA_1RA0LE_1RD0LC_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_10 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1RE_---0LE_0RG0LF_1RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_11 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1RE_---0LE_0RG0LF_1RC1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15003_12 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1RE_---0LE_0RG0RF_0LC0LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_13 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15003_14 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1RG_0LE0RB_1RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
