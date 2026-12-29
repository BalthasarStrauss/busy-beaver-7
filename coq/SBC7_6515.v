(* SBC7_6515.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6515) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_6515_00 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA0RD_0LE0RF_1LF0RE_1LB0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LA0LD_0RE0LF_1RF0LE_1RB0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_01 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA0RD_1LE---_1RE1LF_0LC0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_02 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1LE1LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_03 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1LE1LE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_04 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1LE1LE_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_05 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1LE1LE_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_06 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1RF1LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_07 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1RF1LE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_08 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1RF1LE_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6515_09 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_0LC0LF_1RF1LE_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6515_10 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LB_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6515_11 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6515_12 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LB_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6515_13 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LD_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6515_14 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LD_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
