(* SBC7_12937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_00 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD0RG_1LB0LE_1LF1LA_1RD---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD0LG_1RB0RE_1RF1RA_1LD---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12937_01 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD---_1LA0LE_1LG1RF_0RD0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12937_02 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0RD_1LA0LE_1LC1RF_0RD0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_03 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RF_1LF---_0RG0LF_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_04 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1LG_1LF0RB_0RF0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_05 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_0RD1LE_0LA1RF_0LC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12937_06 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LF_0LC1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12937_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RD_0RE---_1LF1RA_0LA1LB_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LD_0RE0RF_1RA1LF_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12937_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LE_0LA0RG_0RF---_1RA1LB_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_0LA0RE_0RF0LE_0RB1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12937_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_0LA0RE_0RF0RE_1LB1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12937_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_0LA0RG_0RF---_1LG1RA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_0RE0RF_0LC1LF_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12937_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1RF_0RD0LA_1LB---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
