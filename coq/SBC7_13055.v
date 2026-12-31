(* SBC7_13055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RG_0LG0LF_1RE0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_01 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA0RE_0RF0RG_1RA0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13055_02 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA1LG_1LC0RF_1RA0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_03 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13055_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_---0RF_0RG0RF_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13055_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_0RF0RE_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13055_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_0RG0RF_1RA0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0LA_1RF---_1RA1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RF---_1RA1RG_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_1LC0RF_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13055_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RD_1RF---_1LF0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RG_0RF---_1RA1RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13055_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RG_0RF---_1RA1RC_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13055_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RE_0RF---_1RG0LF_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
