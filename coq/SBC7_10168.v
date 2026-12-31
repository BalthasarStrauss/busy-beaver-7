(* SBC7_10168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_01 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RA_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_02 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RB_1LB---_0RD0RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_03 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RB_1LB---_0RD0RC_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_04 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RC_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_05 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE1RA_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_07 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE1RA_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10168_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE1RA_1LB---_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10168_09 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LC1LD_1RE0LG_1RB1LE_1RD1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10168_10 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD0RD_0RE0LF_1RC0LG_1LG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD0LD_0LE0RF_1LC0RG_1RG---_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10168_11 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD0RD_0RE0LF_1RC1LE_1LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD0LD_0LE0RF_1LC1RE_1RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10168_12 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD0RD_0RE0LF_1RC1LE_1LG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD0LD_0LE0RF_1LC1RE_1RG---_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10168_13 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_0LE0RA_1LB---_0RD0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10168_14 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_0LE0RA_1LB---_0RD0RE_0RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
