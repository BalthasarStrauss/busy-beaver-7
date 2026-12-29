(* SBC7_753.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 753) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RF_0LF0LD_0RG0RE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RF_0LF0LF_0RG0RE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RF_0LG0LF_0RG0RE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RF_1LC0LF_0RG0RC_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RF_1LD0LF_0RG0RE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_753_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1LG_0RF1LG_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE1RG_0LF1RG_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_753_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1LG_0RF1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE1RG_0LF1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_753_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1LG_1LA1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE1RG_1RA1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0LD_0LG1LB_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0LD_0LG1LB_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0LE_0RA1LB_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_753_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0RE_0RG0LF_1RD0RG_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_753_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0RE_0RG0LF_1RD1LC_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_753_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0RE_0RG0LF_1RD1LC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_753_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE1RB_---1LB_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
