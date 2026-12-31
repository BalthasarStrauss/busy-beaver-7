(* SBC7_17175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17175_00 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LA1LF_0RG---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17175_01 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LC1RA_0RG0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17175_02 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LF1RA_0RG---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17175_03 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LG1RA_0RG---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_04 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LG1RA_0RG---_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_05 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LF_1LA1RA_0RG---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17175_06 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LF_1LF1RA_0RG---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17175_07 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LF_0RE0RF_0LA1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17175_08 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0RG_0RE0RD_0LF1RC_1RB0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_09 : ~halts (TM_from_str "1RB1RF_1LB0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_10 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE0RD_1LA0LA_1LA0RF_---0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE0LD_1RA0RA_1RA0LF_---0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_11 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE1RD_0RE0LF_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_12 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE1RD_0RE1LA_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_13 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE1RD_0RE1RF_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17175_14 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RE0LD_1LA1RD_1RA0RG_---1LC_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
