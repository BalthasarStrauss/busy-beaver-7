(* SBC7_17147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_00 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RG1LD_1LE0RB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_01 : ~halts (TM_from_str "1RB1RF_0LC1RA_0RE1LD_1LE0LG_1RA0RC_0RB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_02 : ~halts (TM_from_str "1RB1RF_0LC1RA_0RE1LD_1RE0LG_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17147_03 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17147_04 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RE1LD_0LB1LD_1LF0RA_0RE1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17147_05 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RE1LD_1LB0RF_0RD0LG_0LC1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LA_1LE1RD_1RB0LF_0LD0RG_0RC1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17147_06 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LB1LD_1LE0LE_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_07 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LB1LD_1LE0LG_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_08 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LC1LD_1LE0LE_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_09 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LE1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_10 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LE1LD_1LE0LG_1RA0RC_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_11 : ~halts (TM_from_str "1RB1RF_0LC1RB_1LA1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_12 : ~halts (TM_from_str "1RB1RF_0LC1RB_1LA1LD_1LE0LG_1RA0RC_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17147_13 : ~halts (TM_from_str "1RB1RF_0LC1RB_1LG1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17147_14 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF1LD_1LE0LE_0RF0LG_0RA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LF1RD_1RE0RE_0LF0RG_0LA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
