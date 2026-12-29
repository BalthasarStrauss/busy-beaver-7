(* SBC7_5693.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5693) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_5693_00 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA0RE_0RF0LE_1LD1RA_0LE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_5693_01 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA0RG_1RF0LE_1LD0RC_1RA0LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_5693_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA0RG_1RF0LE_1LD1RA_1RA0LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5693_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LB1RD_0LG1RE_0RA0LF_1RA1LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_04 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LB1RD_1RG0LE_1LG1RF_0RC---_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_5693_05 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1LG_0RE1RA_1LC1LF_0LB0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RB_1RD1RG_0LE1LA_1RC1RF_0RB0LD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RF_1RC0LE_0LG1RA_0RD0RC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RF_1RC0LE_0LG1RA_1LE0RC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RF_1RC0LE_1LG1RA_0RD0RC_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RF_1RC0LE_1LG1RA_1LE0RC_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_10 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RF_1RC0LE_1LG1RF_0RD0RC_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5693_11 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RG_1RC0LE_1LF1RE_---1LA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5693_12 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD1LE_0LE1RF_0RA0LB_---1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5693_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD1LE_1RE1RG_1RF0LB_0LE---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5693_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD1LF_0LE1RG_1LC0LB_---0LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
