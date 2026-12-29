(* SBC7_4136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4136_00 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RF_0LE0RG_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4136_01 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RF_0LE1LC_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4136_02 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RF_0LE1RD_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4136_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD0RA_1LA1RE_1RD---_1LB1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_0RD0LA_1RA1LE_1LD---_1RB1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4136_04 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RB_1LE0RA_0LA---_1LE1LG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4136_05 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RB_1LE0RA_1LC0RC_1LG1LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4136_06 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RG_1RE1LD_0RC1RF_1LB0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_4136_07 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RG_1RA0LE_0RA1LD_0LE1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4136_08 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RG_1RE1LD_0RC1RF_1LB0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4136_09 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RB_1LE0RG_0RA1LE_1LB1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4136_10 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RC_1RE0RF_1LB0RG_0LD1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4136_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RC_1RE1RE_1LB0RG_0LD1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4136_12 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RG_1LE1LB_---1LF_1LD1LG_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LG_1RE1RB_---1RF_1RD1RG_1LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4136_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1LC_1RE1RF_1RF1RG_0LE0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4136_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
