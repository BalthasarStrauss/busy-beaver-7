(* SBC7_6130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD0RG_1LB0LF_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD0LG_1RB0RF_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD0RG_1LB0LF_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD0LG_1RB0RF_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD1RG_1LB0LF_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD1LG_1RB0RF_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA0LF_1LD0RD_1RG0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA0RF_1RD0LD_1LG0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_04 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA0LG_1LD0RD_1LB0LF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA0RG_1RD0LD_1RB0RF_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_05 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RG0LD_1LE---_1RA0LB_1LC0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LG0RD_1RE---_1LA0RB_1RC0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6130_06 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RG1RD_1LE1RC_1RA0LD_0LE---_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6130_07 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0RD_1LA0LF_1LC0RC_0LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA0LD_1RA0RF_1RC0LC_0RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6130_08 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0RD_1LA1RF_1LD0RC_---0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA0LD_1RA1LF_1RD0LC_---0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=0001 *)
Lemma sbc7_6130_09 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LC1LD_1LA0LF_1RD0RE_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6130_10 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_0LE0LC_1RA0RG_0RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6130_11 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_0LE0LC_1RA0RG_0RB1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6130_12 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_0LE0LC_1RA0RG_0RB1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6130_13 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_0LE0LC_1RA1RG_0RB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6130_14 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_0LE0LC_1RA1RG_0RB1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
