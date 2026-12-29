(* SBC7_5831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_00 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RF_0LA1LD_0LC---_0RG0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_01 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RF_0LA1LD_0LC---_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_02 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RF_0LA1LG_0LC0RB_0RD1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_03 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RG_1LA0RE_0RC0LF_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_04 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD1LE_0RE1LA_1LF0LB_0LC0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1LD1RE_0LE1RA_1RF0RB_0RC0LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_05 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD1LE_0RE1LA_1LF0LB_0LC1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1LD1RE_0LE1RA_1RF0RB_0RC1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD1LE_0RE1LA_1LF0LB_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1LD1RE_0LE1RA_1RF0RB_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_07 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD1RE_0LA1RA_1LF0LD_1LD---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5831_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD---_1RE0LG_0RF1LB_1LC1RD_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5831_09 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD---_1RE0LG_0RF1LB_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5831_10 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0LF_1LA1RB_1RD1LF_1LG---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5831_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0RG_1RE0LE_0RF1LB_1LC1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5831_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0RG_1RE1RF_0RF1LB_1LC1RD_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5831_13 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1RE_1LA0LB_0LD1LF_1LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1LE_1RA0RB_0RD1RF_1RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5831_14 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1RG_1RE0LE_0RF1LB_1LC1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
