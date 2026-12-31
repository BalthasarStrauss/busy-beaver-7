(* SBC7_12933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD0LF_1LE1RB_0LA0LE_1LG0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD1RG_0LE---_1RA1LF_0LA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12933_02 : ~halts (TM_from_str "1RB0LB_0RC0LC_0LD0RG_1LE1RB_0LA1RF_0RD0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_03 : ~halts (TM_from_str "1RB0LB_0RC0LC_1RD1RF_1LE---_0LA0RF_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA1RG_0RC0RE_1LF---_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12933_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LD_0RF0RG_1LE1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12933_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LD_0RF0RG_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12933_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RA_0LA0RE_0RF---_0RG1LA_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LE1RF_0RC0RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LF0RB_1RA1RG_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LF0RG_0RC1LF_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RF---_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12933_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_1LF---_1RA1RG_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12933_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RG_0RF---_1RA1RG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
