(* SBC7_3273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3273_00 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0RG_1RE0LF_0LD1LA_1RG1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3273_01 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RA_0LA1RE_0RF1LF_1LD1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3273_02 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RA_0LA1RG_0RF1LD_1LD---_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_3273_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RD_0RE0RC_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LD_0LE0LC_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3273_04 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RG_1LA0LF_1LD0RA_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LG_1RA0RF_1RD0LA_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3273_05 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RG_1LA0LF_1LD0RA_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LG_1RA0RF_1RD0LA_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3273_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_0LD0RE_1RE0LE_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3273_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC0LG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3273_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC1RB_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3273_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD0LD_1LE1RB_1LF0LB_0LG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD0RD_1RE1LB_1RF0RB_0RG---_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3273_10 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD0LD_1LE1RB_1LF0RD_0LG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD0RD_1RE1LB_1RF0LD_0RG---_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3273_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD0LG_1LE0LF_1LA0LA_0RA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD0RG_1RE0RF_1RA0RA_0LA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3273_12 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD1LG_1LE0LF_1LA0LA_0RA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD1RG_1RE0RF_1RA0RA_0LA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3273_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD1LG_1LE1RF_0LF0RB_1RC1RD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3273_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA1RF_0LE1RC_1RB0LB_0RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
