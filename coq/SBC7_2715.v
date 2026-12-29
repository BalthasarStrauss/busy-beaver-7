(* SBC7_2715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2715_00 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RE0LD_1LB0RC_0LA1LF_1RG---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_0LE0RD_1RB0LC_0RA1RF_1LG---_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2715_01 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RE0LD_1LB0RG_0LA1LF_1RG---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_0LE0RD_1RB0LG_0RA1RF_1LG---_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2715_02 : ~halts (TM_from_str "1RB0LD_1LC0LE_1LF0LD_0RA0RG_1RG1LC_0LE---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_2715_03 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RA0LB_1RC1RE_0RF1RG_1RD0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2715_04 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RB0LD_1LB1LF_0LA1RF_0RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_1LB0RD_1RB1RF_0RA1LF_0LG---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2715_05 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RB0LD_1LB1LF_0LA1RF_0RG---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_1LB0RD_1RB1RF_0RA1LF_0LG---_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2715_06 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RB0LD_1LB1LF_0LA1RF_0RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_1LB0RD_1RB1RF_0RA1LF_0LG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2715_07 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RE0RA_0RE0RD_1LF0RG_0LB---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2715_08 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RE0RA_0RE0RD_1LF0RG_0LB---_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2715_09 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LE0RA_0RB---_1RA0LA_1RG0RF_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2715_10 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LE0RA_0RB---_1RA0LA_1RG0RF_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2715_11 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LF1LD_0RE---_0RA0LB_0LG1RD_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2715_12 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LE1RD_0RG1RE_0LB0RC_1RC1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2715_13 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LF0RD_1LB1RE_1LA0RG_0LA---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1RF0LD_1RB1LE_1RA0LG_0RA---_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2715_14 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LD_1LB0RE_0RF0RE_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RD_1RB0LE_0LF0LE_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
