(* SBC7_15351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_00 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_0LE0RG_1LA1LB_1RE0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_01 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_0LE1RG_1LA1LB_1RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_02 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB0RG_1LA0RC_1RE0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_03 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB0RG_1LA0RC_1RE1LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_04 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB0RG_1LA0RC_1RE1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_05 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB0RG_1LA1LB_1RE0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_06 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB1RG_1LA0RC_1RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_07 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB1RG_1LA0RC_1RE1LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15351_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD0LE_1LB1RG_1LA1LB_1RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0000 d1a=1 *)
Lemma sbc7_15351_09 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LC1LD_1RE1LA_1LA0LE_1RG1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RC1RD_1LE1RA_1RA0RE_1LG1LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [0;0;0;1] [0;0;0;0] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15351_10 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0RE_1LA0LE_1RG0LC_---1RB_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15351_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE---_1LG1LA_0RC0LC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15351_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE---_1LG1LA_0RC0LC_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15351_13 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RG_0LE---_1RF1LA_0LA0LC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15351_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RG_0LE---_1RF1LA_0LA0LC_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
