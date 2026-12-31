(* SBC7_8467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_8467_00 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RE0RA_0RF1LG_1RC1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_8467_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RE0RG_0LC0LC_1RC0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8467_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RE0RG_0LC0LC_1RC0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_8467_03 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RE0RG_0LC0LD_1RC0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8467_04 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RE0RG_0LC0LD_1RC0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_8467_05 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RE1RG_0LC0LC_1RC0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8467_06 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD0RD_1RE0LF_1LF0RF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD0LD_1LE0RF_1RF0LF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_8467_07 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1RD_0RE0RB_1LF1LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1LD_0LE0LB_1RF1RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8467_08 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1RD_0RE0RB_1LF1RD_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1LD_0LE0LB_1RF1LD_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_8467_09 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE1LD_1LE---_1RB0LB_0RA1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE1RD_1RE---_1LB0RB_0LA1LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_8467_10 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE1LD_1LE---_1RB0LB_0RA1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE1RD_1RE---_1LB0RB_0LA1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8467_11 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RB1RD_0RE0LF_1LF0RB_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LB1LD_0LE0RF_1RF0LB_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8467_12 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RB1RD_1LA0RG_0LD0RB_0RC0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8467_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD0RB_0RE0LF_1LF0RB_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LD0LB_0LE0RF_1RF0LB_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8467_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD0RB_1RE1RG_1LA0LE_1RE1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
