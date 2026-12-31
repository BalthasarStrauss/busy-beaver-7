(* SBC7_20374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_20374_00 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RE_0LE---_1RB0LF_1LG0LB_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_20374_01 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RE_0LE---_1RB0LF_1LG0LB_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_20374_02 : ~halts (TM_from_str "1RB1RG_0RC0RE_0LD0LG_1LE---_1RA0LF_1LC1LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_0RD0RG_1RE---_1LA0RF_1RC1RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_03 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_04 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC1RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20374_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RE_1LE---_1RA0LF_0LB1RD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0RG_1RB0LB_0LC---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RE_0LE0LA_1RB0LB_0LC---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_08 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RE_0LE0RA_1RB0LB_0LC---_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RE_0LE1LA_1RB0LB_0LC---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LE_0LE0RA_1LC1LE_0RD1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20374_11 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20374_12 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_13 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD0RA_1RE---_1LF0LC_1RC0LE_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20374_14 : ~halts (TM_from_str "1RB1RG_0RC1LA_1LD0RD_0LE0LF_1RB1LC_0RA---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LA---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
