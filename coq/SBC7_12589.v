(* SBC7_12589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_00 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA0RB_0RF---_1RG1LG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RG_1RE0LG_1LA0RF_0LD1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12589_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RA_0LA0RE_0RF---_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_03 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RG_0RC1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12589_04 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD0RC_1LD0LE_0LA1RA_0RG1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA0RF_1LE1RF_0RC0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=110010 d1a=- *)
Lemma sbc7_12589_06 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1LA_1LE---_0RF0LF_0LG0LA_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD1RA_1RE---_0LF0RF_0RG0RA_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;1;1] [0] [0;0;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1LD_0RE0RB_1LF1RA_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_1RE0RE_0RC1LF_0RD0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_1RE0RF_0LA0LD_1LE0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12589_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1RF_0RD0LB_0LG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12589_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_---0RF_0RG---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12589_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RF_1RB1RD_---1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12589_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0LB_0LF0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12589_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0LE0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
