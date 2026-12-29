(* SBC7_5142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5142_00 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RE0LD_1RC1LG_0RF---_1LB0RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LE0RD_1LC1RG_0LF---_1RB0LA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5142_01 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RE1LD_1LB0LF_0RD1RG_0RC---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LE1RD_1RB0RF_0LD1LG_0LC---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5142_02 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF0LD_0RE0LE_1LB0RA_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5142_03 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF0LD_0RE0LE_1LB0RA_1RG---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5142_04 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF0LD_0RE0LE_1LB0RE_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5142_05 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF0LD_0RE0LE_1LB0RE_1RG---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5142_06 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF1LD_1LE1LC_0LC0LG_0RD0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LF1RD_1RE1RC_0RC0RG_0LD0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5142_07 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF1LD_1LE1LG_0LC1RB_0RD0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LF1RD_1RE1RG_0RC1LB_0LD0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5142_08 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF1LD_1LE1RF_0LC0LG_0RD0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LF1RD_1RE1LF_0RC0RG_0LD0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_5142_09 : ~halts (TM_from_str "1RB0RC_0LC0LC_0LF0RD_1RE---_1LB0RA_1LG0LC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RC_0RF0LD_1LE---_1RB0LA_1RG0RC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5142_10 : ~halts (TM_from_str "1RB0RC_0LC0LC_0LF0RD_1RE---_1LF0RA_1LG0LC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RC_0RF0LD_1LE---_1RF0LA_1RG0RC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5142_11 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LD0RB_1RE0LG_1RA0RF_0RE---_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5142_12 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LD0RB_1RE0LG_1RA0RF_0RE---_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5142_13 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LD1LD_1RE0LG_1RA0RF_0RE---_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5142_14 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LD1LD_1RE0LG_1RA0RF_0RE---_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
