(* SBC7_12818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0LG_0LE1RA_0RF1LC_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0RG_0RE1LA_0LF1RC_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0LG_0LE1RA_0RF1LC_0LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0RG_0RE1LA_0LF1RC_0RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12818_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LA_0RF0RG_1LE1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12818_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LA_0RF0RG_1RA1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12818_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_0RF0RE_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF---_1RG0RB_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_1RG0RB_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LC0RF_1RA1RG_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12818_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LC0RF_1RG0RB_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RE_0RF0RC_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RF_0RF---_1LC0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12818_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RF_1LD---_0RG0RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12818_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD0LG_1LE0RE_1RC0LF_0LA0LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12818_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD0RC_1LE0RF_1RC0LF_0LA1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
