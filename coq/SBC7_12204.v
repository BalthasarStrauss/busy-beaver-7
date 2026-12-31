(* SBC7_12204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12204_00 : ~halts (TM_from_str "1RB1RG_0LC0LC_0RA1LD_1LE---_1LF0RG_1LC0LC_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12204_01 : ~halts (TM_from_str "1RB1RG_0LC0LC_0RE1LD_1RE1LA_1RF0RB_1RA0RC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_12204_02 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1LB1RF_0RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_12204_03 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1LB1RF_0RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12204_04 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1LB1RF_1RA0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12204_05 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1LB1RF_1RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12204_06 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1LB1RF_1RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_12204_07 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1RF1RF_0RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12204_08 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1RF1RF_1RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_12204_09 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1RC_1RF0RE_0RA0LF_1LB1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12204_10 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1RC_1RF0RE_1RA0LF_1LB1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12204_11 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LF0LD_0LE---_1RF0LB_1LE1LA_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RC_1RF0RD_0RE---_1LF0RB_1RE1RA_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12204_12 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB0LF_0RF---_0RA0RE_0LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12204_13 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB0LF_0RF---_0RA0RE_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12204_14 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
