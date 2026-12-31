(* SBC7_13180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RE_1RG0LF_0LA0RB_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RG_1LD0LF_0LA0RB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_02 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA0RB_0RF---_1RA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_03 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA0RB_0RF---_1RA1LG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_04 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RG_0LE---_0RF1LF_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_05 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RG_0LE---_0RF1LF_0LA0RB_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13180_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD0RC_0RE1RD_1RF---_1LG1RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13180_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1LD_0RE0RG_1LF1RA_0LA---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_1LG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_1RG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1LG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1RG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_0RB0RF_1RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13180_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_0RF0RE_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF---_1RA1LG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_1RG0RB_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13180_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_1RG0RB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
