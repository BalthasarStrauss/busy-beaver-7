(* SBC7_4932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4932_00 : ~halts (TM_from_str "1RB0RB_0LC0LB_0LE0LD_0RE---_1RF1LG_0RG1LA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RB_0RE0RD_0LE---_1LF1RG_0LG1RA_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4932_01 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4932_02 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4932_03 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4932_04 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG1RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4932_05 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE---_1LB1RF_1LE0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4932_06 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RE0LD_1LB0RC_0RF---_1RG0RC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RB_1LE0RD_1RB0LC_0LF---_1LG0LC_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4932_07 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RE0LD_1LB1LE_0RF---_1RG0RC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RB_1LE0RD_1RB1RE_0LF---_1LG0LC_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4932_08 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RE1LD_1LB0LE_0RF---_1RG0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RB_1LE1RD_1RB0RE_0LF---_1LG0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4932_09 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RE0LD_1LB0RE_1RF0LA_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4932_10 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RE0LD_1LB0RE_1RF0LD_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4932_11 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RE0LD_1LB0RE_1RF0LG_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4932_12 : ~halts (TM_from_str "1RB0RB_0LC0LE_0LF0RD_1RE---_1RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4932_13 : ~halts (TM_from_str "1RB0RB_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4932_14 : ~halts (TM_from_str "1RB0RB_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
