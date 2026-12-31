(* SBC7_16593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16593_00 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_---0LF_0RC0LF_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16593_01 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_---0LF_0RC0LF_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16593_02 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_0LA0LF_---0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16593_03 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_0RF0LE_0LB---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16593_04 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_0RF0LE_1LD---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16593_05 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_0RF0LE_1LD---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16593_06 : ~halts (TM_from_str "1RB1RA_0RC1LF_1LD0RE_0RD1LE_0LA1RB_---0LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RF_1RD0LE_0LD1RE_0RA1LB_---0RG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16593_07 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16593_08 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD0RF_0LE0LG_0LG1LF_1LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_16593_09 : ~halts (TM_from_str "1RB1RA_0RC1RE_1RD1RF_1LE0LG_0RC0LD_0RA---_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16593_10 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0LE_1RE0RA_1LC1LB_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_16593_11 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0LE_1RE1LB_1LD1RG_1LC0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16593_12 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LB_0LE---_1RA0LF_1LE1LB_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16593_13 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_0LE---_1LF1LB_1RA0LE_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16593_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_0LE---_1LF1LB_1RA0LE_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
