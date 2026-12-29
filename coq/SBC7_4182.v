(* SBC7_4182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RG1RB_0LD1LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LG1LB_0RD1RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RG1RB_0LD1LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LG1LB_0RD1RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RG1RB_0LD1LE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LG1LB_0RD1RE_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4182_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RG1RB_0LD1LE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LG1LB_0RD1RE_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4182_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RG1RB_0LD1LE_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LG1LB_0RD1RE_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_05 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_1LG1RB_0LD1LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_1RG1LB_0RD1RG_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_06 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_1RG1RB_0LD1LE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_1LG1LB_0RD1RE_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_07 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LA1LD_0RA1RB_0LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RA1RD_0LA1LB_0RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LA1LD_0RG1RB_0LD1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RA1RD_0LG1LB_0RD1RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LA1LD_1RG1RB_0LD1LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RA1RD_1LG1LB_0RD1RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_4182_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_0LA1RB_1LD1RF_1RG0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LA1LD_0RA0LE_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LA_1RA1RD_0LA0RE_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LA1LD_0RA1RB_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LA_1RA1RD_0LA1LB_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4182_13 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LA1LD_1LG1RB_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LA_1RA1RD_1RG1LB_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4182_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1LB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
